module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# The statements

Families are finite sets of subsets of `Fin n`. Everything a reader has to compare with the
paper is in this file. It contains definitions only, and no proofs.
-/

@[expose] public section

open Finset Filter Topology

namespace IncompatibleIntersections

/-- `F` is `r`-wise `s`-intersecting: any `r` members of `F`, repetitions allowed, have at least
`s` common points. For `r = 2` this includes that every member has at least `s` points. -/
def Wise {n : ℕ} (r s : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Fin r → Finset (Fin n), (∀ i, A i ∈ F) →
    s ≤ (univ.filter fun x : Fin n => ∀ i, x ∈ A i).card

open Classical in
/-- The largest density `|F| / 2 ^ n` of a family `F` of subsets of `Fin n` with property `Φ`. -/
noncomputable def best (n : ℕ) (Φ : Finset (Finset (Fin n)) → Prop) : ℝ :=
  ((univ.filter Φ).sup Finset.card : ℕ) / 2 ^ n

/-- The largest density of an `r`-wise `s`-intersecting family. -/
noncomputable def single (r s n : ℕ) : ℝ := best n (Wise r s)

/-- The largest density `W(n; r, s, t)` of a family that is `r`-wise `s`-intersecting and
pairwise `t`-intersecting. -/
noncomputable def joint (r s t n : ℕ) : ℝ := best n fun F => Wise r s F ∧ Wise 2 t F

/-- Being `r`-wise `s`-intersecting and being pairwise `t`-intersecting are incompatible properties:
in the limit, the largest joint density is not larger than the product of the largest densities for
the two properties. This is the definition in Banerjee, Combinatorica 44 (2024), Section 4. -/
def Incompatible (r s t : ℕ) : Prop :=
  liminf (fun n => single r s n * single 2 t n) atTop = liminf (fun n => joint r s t n) atTop

/-- The conjecture of Frankl and Kupavskii, as stated in Banerjee's Conjecture 2. -/
def Conjecture : Prop :=
  ∀ s ≥ 1, ∃ t₀ : ℕ, ∀ t ≥ t₀, Incompatible 3 s t

end IncompatibleIntersections
