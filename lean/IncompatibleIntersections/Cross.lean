module

public import IncompatibleIntersections.Shift
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic

/-!
# Three families that never cover the ground set

This is the complement form of the lemma on three cross-intersecting families. If no
`X ∈ U`, `Y ∈ V`, `Z ∈ C` cover `E`, and any two members of `U` leave two points of `E`
uncovered, then `C` is small in terms of the distance of `U` from half of the cube.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {E : Finset ℕ} {F U V C : Fam}

/-- The character of `S` at `X`. -/
def chi (S X : Finset ℕ) : ℝ := ∏ i ∈ S, if i ∈ X then -1 else 1

lemma chi_mul (S X Y : Finset ℕ) : chi S X * chi S Y = chi S (symmDiff X Y) := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ Y <;> simp [mem_symmDiff, h1, h2]

lemma sum_chi {W : Finset ℕ} (hW : W ⊆ E) :
    ∑ S ∈ E.powerset, chi S W = if W = ∅ then 2^(#E) else 0 := by
  unfold chi
  rw [← prod_one_add]
  split_ifs with h
  · subst h
    simp only [notMem_empty, ite_false, prod_const]
    norm_num
  · obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.1 h
    exact prod_eq_zero (hW hx) (by simp [hx])

/-- The coefficients of a family. -/
def hat (F : Fam) (S : Finset ℕ) : ℝ := ∑ X ∈ F, chi S X

lemma sum_hat_sq (hF : F ⊆ E.powerset) : ∑ S ∈ E.powerset, hat F S ^ 2 = 2^(#E) * #F := by
  have h1 : ∀ S, hat F S ^ 2 = ∑ X ∈ F, ∑ Y ∈ F, chi S (symmDiff X Y) := by
    intro S
    rw [hat, sq, sum_mul_sum]
    exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => chi_mul S X Y
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ X ∈ F, ∑ S ∈ E.powerset, ∑ Y ∈ F, chi S (symmDiff X Y) = 2^(#E) := by
    intro X hX
    rw [sum_comm]
    have h3 : ∀ Y ∈ F, ∑ S ∈ E.powerset, chi S (symmDiff X Y) = if Y = X then 2^(#E) else 0 := by
      intro Y hY
      rw [sum_chi ((symmDiff_le_sup (a := X) (b := Y)).trans
        (union_subset (mem_powerset.1 (hF hX)) (mem_powerset.1 (hF hY))))]
      have : symmDiff X Y = ∅ ↔ Y = X := by
        rw [← bot_eq_empty, symmDiff_eq_bot]; exact eq_comm
      simp only [this]
    rw [sum_congr rfl h3, sum_ite_eq' F X, ite_eq_left hX]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]

lemma card_half (hU : ∀ X ∈ U, X ⊆ E) (h : ∀ X ∈ U, ∀ Y ∈ U, X ∪ Y ≠ E) : 2 * #U ≤ 2^(#E) := by
  have h1 : #(U.image fun X => E \ X) = #U := card_image_of_injOn fun X hX Y hY e => by
    have e : E \ X = E \ Y := e
    rw [← Finset.sdiff_sdiff_eq_self (hU X hX), e, Finset.sdiff_sdiff_eq_self (hU Y hY)]
  have h2 : Disjoint U (U.image fun X => E \ X) := by
    rw [disjoint_right]
    intro Y hY hY'
    obtain ⟨X,hX,rfl⟩ := mem_image.1 hY
    exact h X hX _ hY' (union_sdiff_of_subset (hU X hX))
  have h3 : U ∪ U.image (fun X => E \ X) ⊆ E.powerset := by
    refine union_subset (fun X hX => mem_powerset.2 (hU X hX)) fun Y hY => ?_
    obtain ⟨X,-,rfl⟩ := mem_image.1 hY
    exact mem_powerset.2 sdiff_subset
  have := card_le_card h3
  rw [card_union_of_disjoint h2, h1, card_powerset] at this
  omega

/-- A family in which any two members leave two points uncovered contains less than half of
all sets. -/
lemma card_lt_half (hU : ∀ X ∈ U, X ⊆ E) (h : ∀ X ∈ U, ∀ Y ∈ U, #(X ∪ Y) + 2 ≤ #E) :
    2 * #U < 2^(#E) := by
  have hne : ∀ X ∈ U, ∀ Y ∈ U, X ∪ Y ≠ E := fun X hX Y hY e => by
    have := h X hX Y hY; rw [e] at this; omega
  refine lt_of_le_of_ne (card_half hU hne) fun e => ?_
  -- every set or its complement is a member
  have key : ∀ X ⊆ E, X ∉ U → E \ X ∈ U := by
    intro X hX hXU
    by_contra hn
    have h1 : #(U.image fun X => E \ X) = #U := card_image_of_injOn fun X hX Y hY e => by
      have e : E \ X = E \ Y := e
      rw [← Finset.sdiff_sdiff_eq_self (hU X hX), e, Finset.sdiff_sdiff_eq_self (hU Y hY)]
    have h2 : Disjoint U (U.image fun X => E \ X) := by
      rw [disjoint_right]
      intro Y hY hY'
      obtain ⟨X,hX,rfl⟩ := mem_image.1 hY
      exact hne X hX _ hY' (union_sdiff_of_subset (hU X hX))
    have h3 : insert X (U ∪ U.image (fun X => E \ X)) ⊆ E.powerset := by
      refine insert_subset (mem_powerset.2 hX) (union_subset
        (fun X hX => mem_powerset.2 (hU X hX)) fun Y hY => ?_)
      obtain ⟨X,-,rfl⟩ := mem_image.1 hY
      exact mem_powerset.2 sdiff_subset
    have h4 : X ∉ U ∪ U.image (fun X => E \ X) := by
      intro h
      rcases mem_union.1 h with h | h
      · exact hXU h
      · obtain ⟨Y,hY,rfl⟩ := mem_image.1 h
        rw [Finset.sdiff_sdiff_eq_self (hU Y hY)] at hn
        exact hn hY
    have := card_le_card h3
    rw [card_insert_of_notMem h4, card_union_of_disjoint h2, h1, card_powerset] at this
    omega
  have Une : U.Nonempty := by
    rw [← card_pos]
    have : 0 < 2^(#E) := by positivity
    omega
  obtain ⟨X,hX,mx⟩ := exists_max_image U card Une
  have h1 := h X hX X hX
  rw [union_self] at h1
  obtain ⟨x,hx,hx'⟩ := exists_of_ssubset ((hU X hX).ssubset_of_ne fun e => by
    rw [e] at h1; omega)
  have h2 : insert x X ∉ U := fun h => by
    have := mx _ h; rw [card_insert_of_notMem hx'] at this; omega
  have h3 := h X hX _ (key _ (insert_subset hx (hU X hX)) h2)
  have h4 : E ⊆ insert x (X ∪ (E \ insert x X)) := by
    intro z hz
    simp only [mem_insert, mem_union, mem_sdiff]
    tauto
  have h5 := (card_le_card h4).trans (card_insert_le _ _)
  omega

/-- The coefficients of `U` are small. -/
lemma hat_small (hU : ∀ X ∈ U, X ⊆ E) (down : ∀ X ∈ U, ∀ Y ⊆ X, Y ∈ U)
    (h : ∀ X ∈ U, ∀ Y ∈ U, #(X ∪ Y) + 2 ≤ #E) {S : Finset ℕ} (hS : S ⊆ E) (ne : S ≠ ∅) :
    |hat U S| ≤ 2^(#E) / 2 - #U := by
  obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.1 ne
  have jE := hS hj
  set A := U.filter fun X => j ∉ X with hA
  set B := U.filter fun X => ¬ j ∉ X with hB
  have cAB : #A + #B = #U := card_filter_add_card_filter_not _
  -- the sets with `j` correspond to sets without `j`
  set B' := B.image fun X => X.erase j with hB'
  have injB : Set.InjOn (fun X : Finset ℕ => X.erase j) (B : Set (Finset ℕ)) := by
    intro X hX Y hY e
    have a := not_not.1 (mem_filter.1 (mem_coe.1 hX)).2
    have b := not_not.1 (mem_filter.1 (mem_coe.1 hY)).2
    have e : X.erase j = Y.erase j := e
    rw [← insert_erase a, ← insert_erase b, e]
  have cB : #B' = #B := card_image_of_injOn injB
  have sub : B' ⊆ A := by
    intro Y hY
    obtain ⟨X,hX,rfl⟩ := mem_image.1 hY
    exact mem_filter.2 ⟨down X (mem_filter.1 hX).1 _ (erase_subset _ _),by simp⟩
  have flip : ∀ X ∈ B, chi S X = - chi S (X.erase j) := by
    intro X hX
    have jX := not_not.1 (mem_filter.1 hX).2
    unfold chi
    rw [← mul_prod_erase S _ hj, ← mul_prod_erase S _ hj]
    have : ∏ i ∈ S.erase j, (if i ∈ X.erase j then (-1:ℝ) else 1) =
        ∏ i ∈ S.erase j, if i ∈ X then (-1:ℝ) else 1 := by
      refine prod_congr rfl fun i hi => ?_
      have := (mem_erase.1 hi).1
      simp [mem_erase, this]
    rw [this]
    simp [jX]
  have e1 : hat U S = ∑ X ∈ A \ B', chi S X := by
    have h1 : hat U S = ∑ X ∈ A, chi S X + ∑ X ∈ B, chi S X :=
      (sum_filter_add_sum_filter_not U (fun X => j ∉ X) _).symm
    have h2 : ∑ X ∈ B, chi S X = - ∑ X ∈ B', chi S X := by
      rw [sum_image injB, ← sum_neg_distrib]
      exact sum_congr rfl flip
    rw [h1, h2, ← sum_sdiff sub]
    ring
  have abs1 : ∀ X, |chi S X| = 1 := by
    intro X
    unfold chi
    rw [abs_prod]
    refine prod_eq_one fun i _ => ?_
    split_ifs <;> simp
  have e2 : |hat U S| ≤ #(A \ B') := by
    rw [e1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [abs1]
  have e3 : 2 * #A ≤ 2^(#(E.erase j)) := by
    refine card_half (fun X hX => ?_) fun X hX Y hY e => ?_
    · obtain ⟨h1,h2⟩ := mem_filter.1 hX
      exact fun z hz => mem_erase.2 ⟨fun e => h2 (e ▸ hz),hU X h1 hz⟩
    · have := h X (mem_filter.1 hX).1 Y (mem_filter.1 hY).1
      rw [e, card_erase_of_mem jE] at this
      omega
  have e4 : 2^(#(E.erase j)) * 2 = 2^(#E) := by
    rw [← pow_succ, card_erase_of_mem jE]
    congr 1
    have := card_pos.2 ⟨j,jE⟩
    omega
  have e5 := card_sdiff_add_card_eq_card sub
  have e6 : 2 * (#(A \ B') + #U) ≤ 2^(#E) := by omega
  have e7 : (2:ℝ) * (#(A \ B') + #U) ≤ 2^(#E) := by exact_mod_cast e6
  linarith

/-- The lemma on three families. -/
theorem cross (hU : ∀ X ∈ U, X ⊆ E) (hV : ∀ X ∈ V, X ⊆ E) (hC : ∀ X ∈ C, X ⊆ E)
    (down : ∀ X ∈ U, ∀ Y ⊆ X, Y ∈ U) (h : ∀ X ∈ U, ∀ Y ∈ U, #(X ∪ Y) + 2 ≤ #E)
    (no : ∀ X ∈ U, ∀ Y ∈ V, ∀ Z ∈ C, X ∪ Y ∪ Z ≠ E) :
    (#U:ℝ)^2 * #V * #C ≤ (2^(#E) / 2 - #U)^2 * (2^(#E))^2 := by
  set M : ℝ := 2^(#E) with hM
  set δ : ℝ := M / 2 - #U with hδ
  have Mpos : 0 < M := by positivity
  have δpos : 0 ≤ δ := by
    have h1 := card_lt_half hU h
    have h2 : (2:ℝ) * #U < 2^(#E) := by exact_mod_cast h1
    rw [hδ, hM]; linarith
  let C' : Fam := C.image fun Z => E \ Z
  have cC : #C' = #C := card_image_of_injOn fun X hX Y hY e => by
    have e : E \ X = E \ Y := e
    rw [← Finset.sdiff_sdiff_eq_self (hC X hX), e, Finset.sdiff_sdiff_eq_self (hC Y hY)]
  have hC' : ∀ Z ∈ C', Z ⊆ E := fun Z hZ => by
    obtain ⟨X,-,rfl⟩ := mem_image.1 hZ; exact sdiff_subset
  -- the triple sum vanishes
  have zero : ∑ S ∈ E.powerset, hat U S * (hat V S * hat C' S) = 0 := by
    have h1 : ∀ S, hat U S * (hat V S * hat C' S) =
        ∑ X ∈ U, ∑ Y ∈ V, ∑ Z ∈ C', chi S (symmDiff X (symmDiff Y Z)) := by
      intro S
      rw [hat, hat, hat, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun X _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun Y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun Z _ => ?_
      rw [chi_mul, chi_mul]
    simp only [h1]
    rw [sum_comm]
    refine sum_eq_zero fun X hX => ?_
    rw [sum_comm]
    refine sum_eq_zero fun Y hY => ?_
    rw [sum_comm]
    refine sum_eq_zero fun Z hZ => ?_
    have hYZ : symmDiff Y Z ⊆ E := symmDiff_le_sup.trans (union_subset (hV Y hY) (hC' Z hZ))
    rw [sum_chi (symmDiff_le_sup.trans (union_subset (hU X hX) hYZ)), ite_eq_right]
    intro e
    rw [← bot_eq_empty, symmDiff_eq_bot] at e
    obtain ⟨W,hW,rfl⟩ := mem_image.1 hZ
    refine no X hX Y hY W hW (subset_antisymm
      (union_subset (union_subset (hU X hX) (hV Y hY)) (hC W hW)) fun z hz => ?_)
    rw [e]
    simp only [mem_union, mem_symmDiff, mem_sdiff]
    tauto
  have at0 : ∀ F : Fam, hat F ∅ = #F := fun F => by simp [hat, chi]
  rw [← add_sum_erase _ _ (empty_mem_powerset E), at0, at0, at0, cC] at zero
  have bound : (#U:ℝ) * (#V * #C) ≤ δ * ∑ S ∈ E.powerset, |hat V S| * |hat C' S| := by
    calc (#U:ℝ) * (#V * #C) = -∑ S ∈ E.powerset.erase ∅, hat U S * (hat V S * hat C' S) := by
          linarith
      _ ≤ |∑ S ∈ E.powerset.erase ∅, hat U S * (hat V S * hat C' S)| := neg_le_abs _
      _ ≤ ∑ S ∈ E.powerset.erase ∅, |hat U S * (hat V S * hat C' S)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ E.powerset.erase ∅, δ * (|hat V S| * |hat C' S|) := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨h1,h2⟩ := mem_erase.1 hS
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hat_small hU down h (mem_powerset.1 h2) h1)
            (by positivity)
      _ ≤ ∑ S ∈ E.powerset, δ * (|hat V S| * |hat C' S|) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
      _ = _ := (mul_sum _ _ _).symm
  have cs := sum_mul_sq_le_sq_mul_sq E.powerset (fun S => |hat V S|) (fun S => |hat C' S|)
  simp only [sq_abs] at cs
  rw [sum_hat_sq fun X hX => mem_powerset.2 (hV X hX),
    sum_hat_sq fun X hX => mem_powerset.2 (hC' X hX), cC, ← hM] at cs
  have sq1 : ((#U:ℝ) * (#V * #C))^2 ≤ δ^2 * (M * #V * (M * #C)) := by
    calc _ ≤ (δ * ∑ S ∈ E.powerset, |hat V S| * |hat C' S|)^2 := by gcongr
      _ = δ^2 * (∑ S ∈ E.powerset, |hat V S| * |hat C' S|)^2 := by ring
      _ ≤ _ := by gcongr
  rcases Nat.eq_zero_or_pos #V with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_mul]; positivity
  rcases Nat.eq_zero_or_pos #C with h0' | h0'
  · rw [h0']; simp only [Nat.cast_zero, mul_zero]; positivity
  have pos : (0:ℝ) < #V * #C := by
    have a : (0:ℝ) < #V := by exact_mod_cast h0
    have b : (0:ℝ) < #C := by exact_mod_cast h0'
    positivity
  refine le_of_mul_le_mul_right ?_ pos
  calc _ = ((#U:ℝ) * (#V * #C))^2 := by ring
    _ ≤ _ := sq1
    _ = _ := by ring

end IncompatibleIntersections
