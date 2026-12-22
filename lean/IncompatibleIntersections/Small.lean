module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic
public import IncompatibleIntersections.Shift

/-!
# Antichains are small
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

lemma central (l : ℕ) : (3*l+1) * (Nat.centralBinom l)^2 ≤ 4^(2*l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Nat.succ_mul_centralBinom_succ l
    set a := Nat.centralBinom l
    set b := Nat.centralBinom (l+1)
    have e : (l+1)^2 * ((3*(l+1)+1)*b^2) = (3*l+4) * (2*(2*l+1)*a)^2 := by rw [← h]; ring
    have pos : 0 < (l+1)^2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ pos
    rw [e]
    calc (3*l+4) * (2*(2*l+1)*a)^2 = (4*((3*l+4)*(2*l+1)^2)) * a^2 := by ring
      _ ≤ (4*((2*l+2)^2*(3*l+1))) * a^2 := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 ?_)
          nlinarith
      _ = (l+1)^2 * (16*((3*l+1)*a^2)) := by ring
      _ ≤ (l+1)^2 * (16*4^(2*l)) := by gcongr
      _ = (l+1)^2 * 4^(2*(l+1)) := by rw [show 2*(l+1) = 2*l+2 by ring, pow_add]; ring

lemma middle (n : ℕ) : (3*(n/2)+1) * (n.choose (n/2))^2 ≤ 4^n := by
  obtain ⟨l,rfl | rfl⟩ := Nat.even_or_odd' n
  · have : 2*l/2 = l := by omega
    rw [this]
    exact central l
  · have e : (2*l+1)/2 = l := by omega
    rw [e]
    have h : (2*l+1).choose l ≤ 2 * Nat.centralBinom l := by
      rcases l with _ | l
      · simp
      · have h1 := Nat.choose_le_centralBinom l (l+1)
        have h2 := Nat.choose_le_centralBinom (l+1) (l+1)
        have h3 := Nat.choose_succ_succ (2*(l+1)) l
        simp only [Nat.succ_eq_add_one] at h3
        omega
    calc _ ≤ (3*l+1) * (2*Nat.centralBinom l)^2 := by gcongr
      _ = 4 * ((3*l+1) * (Nat.centralBinom l)^2) := by ring
      _ ≤ 4 * 4^(2*l) := Nat.mul_le_mul_left 4 (central l)
      _ = 4^(2*l+1) := by ring

/-- The middle binomial coefficient is a small part of `2 ^ n`. -/
lemma middle_small (c : ℕ) : ∃ n₀, ∀ n ≥ n₀, c * n.choose (n/2) ≤ 2^n := by
  refine ⟨2*c^2,fun n hn => ?_⟩
  have h := middle n
  have h1 : c^2 ≤ 3*(n/2)+1 := by omega
  have h2 : (c * n.choose (n/2))^2 ≤ (2^n)^2 := by
    calc _ = c^2 * (n.choose (n/2))^2 := by ring
      _ ≤ (3*(n/2)+1) * (n.choose (n/2))^2 := by gcongr
      _ ≤ 4^n := h
      _ = (2^n)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h2

/-- Sperner's theorem for sets of natural numbers. -/
lemma sperner_range {n : ℕ} {D : Fam} (sub : ∀ A ∈ D, A ⊆ range n)
    (h : ∀ A ∈ D, ∀ B ∈ D, A ⊆ B → A = B) : #D ≤ n.choose (n/2) := by
  classical
  let g : Finset ℕ → Finset (Fin n) := fun A => univ.filter fun i => (i:ℕ) ∈ A
  have key : ∀ A ∈ D, ∀ B, g A ⊆ g B → A ⊆ B := by
    intro A hA B hB z hz
    have hz' := mem_range.1 (sub A hA hz)
    exact (mem_filter.1 (hB (mem_filter.2 ⟨mem_univ (⟨z,hz'⟩ : Fin n),hz⟩))).2
  have inj : Set.InjOn g D := fun A hA B hB e =>
    (key A hA B e.subset).antisymm (key B hB A e.symm.subset)
  rw [← card_image_of_injOn inj]
  have := IsAntichain.sperner (α := Fin n) (𝒜 := D.image g) (by
    intro X hX Y hY ne hXY
    obtain ⟨A,hA,rfl⟩ := mem_image.1 (mem_coe.1 hX)
    obtain ⟨B,hB,rfl⟩ := mem_image.1 (mem_coe.1 hY)
    exact ne (by rw [h A hA B hB (key A hA B hXY)]))
  simpa using this

end IncompatibleIntersections
