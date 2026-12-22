# Lean proof of the Frankl–Kupavskii conjecture

| Paper | Lean |
| --- | --- |
| Definitions, statement of the conjecture | `Statement.lean`: `Wise`, `single`, `joint`, `Incompatible`, `Conjecture` |
| Theorem 1 | `half` in `Main.lean` |
| The conjecture, and its version for every $r\ge3$ | `conjecture`, `incompatible` in `Main.lean` |

A reader who wants to know what is proved needs `Statement.lean` and the last three theorems of `Main.lean`. The other files prove them.

| File | Contents |
| --- | --- |
| `Shift.lean` | Complements, right shifts, Lemma 3 (`exists_nice`) |
| `Pivot.lean` | Pivots, tight tuples and exchanges, Lemmas 4 and 5 |
| `Project.lean`, `Count.lean` | Projection along the last points, Lemmas 7 and 8 |
| `Uniform.lean` | Lemma 9 (`compare`) and Proposition 10 (`uniform`) |
| `Extremal.lean` | Lemma 6 (`return_tuple`) and Theorem 11 (`no_pivots`, `from_core`) |
| `Small.lean` | Binomial coefficients and Sperner's theorem for `range n` |
| `Stability.lean` | Proposition 12 (`stability`) |
| `Cross.lean` | Lemma 16 (`cross`) |
| `Prefix.lean` | Lemmas 17 and 18 (`prefix_sum`, `few_poor`) |
| `Upper.lean`, `Lower.lean` | The two bounds in Section 9 |
| `Translate.lean` | From complements in `range n` to subsets of `Fin n` |
| `Audit.lean` | Prints the axioms used |

## Checking the proof

With [Elan](https://github.com/leanprover/elan) installed, run in this folder:

```sh
lake exe cache get        # prebuilt mathlib, several GB
lake build
lake env lean Audit.lean
```

The last command should list only `propext`, `Classical.choice` and `Quot.sound` for each theorem. For a second pass through the kernel, run `lake env leanchecker` with the names of the modules, for example `IncompatibleIntersections.Main`.

`lean-toolchain` pins Lean 4.37.0-rc2 and `lake-manifest.json` pins mathlib at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

AI agents wrote this proof. No person has checked it.
