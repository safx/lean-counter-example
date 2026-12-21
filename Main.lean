import Std.Async.TCP
import Std.Net.Addr

open Std.Async
open Std.Net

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
-- 3. HTTPレスポンス生成とルーティング
-- ==========================================
def stateToJson (s : State) : String :=
  s!"\{\"count_1\": {s.count_1}, \"count_2\": {s.count_2}}"

def httpResponse (status : String) (contentType : String) (body : String) : ByteArray :=
  let res :=
    s!"HTTP/1.1 {status}\r\n" ++
    s!"Content-Type: {contentType}; charset=utf-8\r\n" ++
    s!"Content-Length: {body.utf8ByteSize}\r\n" ++
    "Connection: close\r\n\r\n" ++
    body
  res.toUTF8

def parseAction (path : String) : Option Action :=
  match path with
  | "/api/increment_1" => some .increment_1
  | "/api/decrement_1" => some .decrement_1
  | "/api/increment_2" => some .increment_2
  | "/api/decrement_2" => some .decrement_2
  | _                  => none

def handleClient (stateRef : IO.Ref State) (client : TCP.Socket.Client) : Async Unit := do
  match ← client.recv? 4096 with
  | none =>
    pure ()
  | some bytes =>
    let req := String.fromUTF8! bytes
    let firstLine := (req.splitOn "\r\n").headD ""
    let parts := firstLine.splitOn " "
    let path := parts.getD 1 "/"

    let responseBytes ←
      if path == "/" then
        pure (httpResponse "200 OK" "text/html" indexHtml)
      else if path.startsWith "/api/" then
        let newState ← match parseAction path with
          | some act =>
            stateRef.modifyGet fun s =>
              let next := update s act
              (next, next)
          | none =>
            stateRef.get
        pure (httpResponse "200 OK" "application/json" (stateToJson newState))
      else
        pure (httpResponse "404 Not Found" "text/plain" "Not Found")

    client.send responseBytes
    client.shutdown

def tcpServer (stateRef : IO.Ref State) : Async Unit := do
  let server ← TCP.Socket.Server.mk
  let addr := SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 8080 }
  server.bind addr
  server.listen 128
  IO.println "Server running at http://127.0.0.1:8080"

  while true do
    let client ← server.accept
    -- Async.background の代わりに MonadAsync.async を使用
    let _ ← async (handleClient stateRef client)

def main : IO Unit := do
  let stateRef ← IO.mkRef { count_1 := 0, count_2 := 0 }
  let task ← (tcpServer stateRef).toIO
  -- BaseIO (Except IO.Error Unit) を IO Unit に変換して待機
  IO.ofExcept (← IO.wait task)
