# lean-counter-example

![](demo.gif)

A small web app written in Lean 4, whose state transitions are formally verified.

The app has two counters, `count_1` and `count_2`, and keeps the invariant `0 ≤ count_1 ≤ count_2`:

- `increment_1`: adds 1 to `count_1`, but never above `count_2`
- `decrement_1`: subtracts 1 from `count_1`, but never below 0
- `increment_2`: adds 1 to `count_2`
- `decrement_2`: subtracts 1 from `count_2`, but never below `count_1`

The server and the HTML frontend are written in Lean as well, using `Std.Http`, the HTTP/1.1 server library that ships with Lean (4.31.0 and later).

## What is proved

All theorems are in `Main.lean` and are checked by `lake build`: the build fails if any proof is broken.

- `update_preserves_valid`: for any state that satisfies `Valid` (`0 ≤ count_1 ≤ count_2`) and any action, the next state also satisfies `Valid`.
- Per-action theorems: `update_c1_inc`, `update_c1_dec`, `update_c1_dec0`, `update_c2_inc`, `update_c2_dec`, `update_c2_decN`.

Only the `update` function is verified. The HTTP handling, the request parsing and the frontend are not.

## Requirements

- [elan](https://github.com/leanprover/elan). It installs the Lean version in `lean-toolchain` (4.36.0) on the first build.

## Run

```sh
lake exe counter
```

Then open http://127.0.0.1:8080 in a browser.

## API

| Method and path | Description |
| --- | --- |
| `GET /` | The HTML frontend |
| `POST /api/increment_1` | Applies the action and returns the new state |
| `POST /api/decrement_1` | Same as above |
| `POST /api/increment_2` | Same as above |
| `POST /api/decrement_2` | Same as above |
| `POST /api/state` | Returns the current state without changing it |

The state is returned as JSON, for example `{"count_1": 0, "count_2": 1}`. Any other path under `/api/` also returns the current state, and every other path returns 404.
