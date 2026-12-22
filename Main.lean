import Std.Http

open Std.Async
open Std.Http

-- ==========================================
-- 1. 証明済みのドメインロジック（そのまま使用）
-- ==========================================
structure State where
  count_1 : Int
  count_2 : Int
  deriving Repr, DecidableEq

inductive Action where
  | increment_1
  | decrement_1
  | increment_2
  | decrement_2

def update (state : State) (action : Action) : State :=
  match action with
  | .increment_1 => { count_1 := min (state.count_1 + 1) state.count_2, count_2 := state.count_2 }
  | .decrement_1 => { count_1 := max 0 (state.count_1 - 1), count_2 := state.count_2 }
  | .increment_2 => { count_1 := state.count_1, count_2 := state.count_2 + 1 }
  | .decrement_2 => { count_1 := state.count_1, count_2 := max state.count_1 (state.count_2 - 1) }

-- 各操作についての定理
theorem update_c1_inc (s : State) (h : s.count_1 = s.count_2) : (update s Action.increment_1).count_1 = s.count_1 := by
  simp [update]; omega

theorem update_c1_dec (s : State) (h : s.count_1 > 0) : (update s Action.decrement_1).count_1 = s.count_1 - 1 := by
  simp [update]; omega

theorem update_c1_dec0 (s : State) (h : s.count_1 = 0) : (update s Action.decrement_1).count_1 = 0 := by
  simp [update]; omega

theorem update_c2_inc (s : State) : (update s Action.increment_2).count_2 = s.count_2 + 1 := by
  simp [update]

theorem update_c2_dec (s : State) (h : s.count_1 < s.count_2) : (update s Action.decrement_2).count_2 = s.count_2 - 1 := by
  simp [update]; omega

theorem update_c2_decN (s : State) (h : s.count_1 = s.count_2) : (update s Action.decrement_2).count_2 = s.count_1 := by
  simp [update]; omega

-- 不変条件: 0 ≤ count_1 ≤ count_2 はどの操作でも保たれる
def Valid (s : State) : Prop :=
  0 ≤ s.count_1 ∧ s.count_1 ≤ s.count_2

theorem update_preserves_valid (s : State) (a : Action) (h : Valid s) : Valid (update s a) := by
  cases a <;> simp [update, Valid] at * <;> omega

-- ==========================================
-- 2. フロントエンド（HTML + Vanilla JS）
-- ==========================================
def indexHtml : String :=
"<!DOCTYPE html>
<html lang='en'>
<head>
  <meta charset='UTF-8'>
  <title>Verified Lean Counter</title>
  <style>
    body { font-family: sans-serif; max-width: 400px; margin: 40px auto; text-align: center; }
    .box { border: 1px solid #ccc; padding: 16px; margin: 12px 0; border-radius: 8px; }
    .box div { margin-bottom: 0.5rem; }
    .box strong { font-size: 2rem; }
    button { font-size: 1.1rem; padding: 6px 14px; margin: 0 4px; cursor: pointer; }
  </style>
</head>
<body>
  <h2>Verified Lean 4 Counter</h2>
  <p>Invariant: 0 &le; count_1 &le; count_2</p>
  <div class='box'>
    <div>count_1</div>
    <button onclick=\"send('decrement_1')\">-</button>
    <strong id='c1'>0</strong>
    <button onclick=\"send('increment_1')\">+</button>
  </div>
  <div class='box'>
    <div>count_2</div>
    <button onclick=\"send('decrement_2')\">-</button>
    <strong id='c2'>0</strong>
    <button onclick=\"send('increment_2')\">+</button>
  </div>
  <script>
    async function send(act) {
      const res = await fetch('/api/' + act, { method: 'POST' });
      const data = await res.json();
      document.getElementById('c1').textContent = data.count_1;
      document.getElementById('c2').textContent = data.count_2;
    }
    send('state'); // fetch the initial state
  </script>
</body>
</html>"

-- ==========================================
-- 3. ルーティングと HTTP サーバー（Std.Http）
-- ==========================================
def stateToJson (s : State) : String :=
  s!"\{\"count_1\": {s.count_1}, \"count_2\": {s.count_2}}"

def parseAction (path : String) : Option Action :=
  match path with
  | "/api/increment_1" => some .increment_1
  | "/api/decrement_1" => some .decrement_1
  | "/api/increment_2" => some .increment_2
  | "/api/decrement_2" => some .decrement_2
  | _                  => none

structure CounterHandler where
  stateRef : IO.Ref State

instance : Server.Handler CounterHandler where
  onRequest self req := do
    let path := toString req.line.uri.path
    if path == "/" then
      Response.ok |>.html indexHtml
    else if path.startsWith "/api/" then
      let newState ← match parseAction path with
        | some act =>
          self.stateRef.modifyGet fun s =>
            let next := update s act
            (next, next)
        | none =>
          self.stateRef.get
      Response.ok |>.json (stateToJson newState)
    else
      Response.notFound |>.text "Not Found"

def main : IO Unit := do
  let stateRef ← IO.mkRef { count_1 := 0, count_2 := 0 }
  Async.block do
    let addr : Std.Net.SocketAddress := .v4 ⟨.ofParts 127 0 0 1, 8080⟩
    let server ← Server.serve addr (CounterHandler.mk stateRef)
    IO.println "Server running at http://127.0.0.1:8080"
    server.waitShutdown
