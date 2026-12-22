module

public import IncompatibleIntersections.Shift
public import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Pivots and exchanges

The last point of the ground set `range (m+1)` is `m`. A pivot is a member of `D` that does not
contain `m` and cannot be enlarged by `m`. If we add `m` to the pivots in `S` and remove those in
`M`, then the family stays admissible as long as every tight tuple that meets `S` also meets `M`.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s m k n : ℕ} {D S M : Fam} {F G A B : Finset ℕ}

/-- The pivots of `D` with respect to the point `m`. -/
def piv (m : ℕ) (D : Fam) : Fam := D.filter fun F => m ∉ F ∧ insert m F ∉ D

lemma mem_piv : F ∈ piv m D ↔ F ∈ D ∧ m ∉ F ∧ insert m F ∉ D := by simp [piv]

lemma mv_last (nice : Nice (m+1) D) (sub : ∀ A ∈ D, A ⊆ range (m+1)) {x : ℕ} (hA : A ∈ D)
    (hx : x ∈ A) (hm : m ∉ A) : mv x m A ∈ D := by
  have h1 : x < m+1 := mem_range.1 (sub A hA hx)
  have h2 : x ≠ m := fun h => hm (h ▸ hx)
  exact nice.right A hA x hx m hm (by omega) (by omega)

/-- No pivot is properly contained in a member that avoids `m`. -/
lemma piv_max (nice : Nice (m+1) D) (sub : ∀ A ∈ D, A ⊆ range (m+1)) (hF : F ∈ piv m D)
    (hA : A ∈ D) (hm : m ∉ A) (h : F ⊆ A) : F = A := by
  by_contra ne
  obtain ⟨x,hx,hx'⟩ := exists_of_ssubset (h.ssubset_of_ne ne)
  refine (mem_piv.1 hF).2.2 (nice.down _ (mv_last nice sub hA hx hm) _ ?_)
  intro z hz
  rcases mem_insert.1 hz with rfl | hz
  · simp [mem_mv]
  · exact mem_mv.2 (Or.inr ⟨fun e => hx' (e ▸ hz),h hz⟩)

lemma piv_antichain (nice : Nice (m+1) D) (sub : ∀ A ∈ D, A ⊆ range (m+1)) :
    IsAntichain (· ⊆ ·) (piv m D : Set (Finset ℕ)) := by
  intro F hF G hG ne h
  have hG' := mem_piv.1 (mem_coe.1 hG)
  exact ne (piv_max nice sub (mem_coe.1 hF) hG'.1 hG'.2.1 h)

/-- Members that avoid `m` and leave only `s-1` points of `range m` uncovered are pairwise
disjoint pivots. -/
lemma tight (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) {f : Fin r → Finset ℕ}
    (hf : ∀ i, f i ∈ D) (hm : ∀ i, m ∉ f i) (hc : m+1 ≤ #(univ.biUnion f) + s) :
    (∀ i, f i ∈ piv m D) ∧ (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ ∑ i, #(f i) + s = m+1 := by
  have key : ∀ i (C : Finset ℕ), C ∈ D → m ∈ C → (∀ z ∈ f i, z ∉ C → ∃ j, j ≠ i ∧ z ∈ f j) →
      False := by
    intro i C hC mC h
    have := adm.cov (Function.update f i C) (by
      intro j
      by_cases e : j = i
      · subst e; simpa using hC
      · rw [Function.update_of_ne e]; exact hf j)
    have sub : insert m (univ.biUnion f) ⊆ univ.biUnion (Function.update f i C) := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_biUnion.2 ⟨i,mem_univ _,by simpa using mC⟩
      · obtain ⟨j,-,hj⟩ := mem_biUnion.1 hz
        have other : ∀ j, j ≠ i → z ∈ f j → z ∈ univ.biUnion (Function.update f i C) := by
          intro j e hj
          exact mem_biUnion.2 ⟨j,mem_univ _,by rwa [Function.update_of_ne e]⟩
        by_cases e : j = i
        · subst e
          by_cases hz' : z ∈ C
          · exact mem_biUnion.2 ⟨j,mem_univ _,by simpa using hz'⟩
          · obtain ⟨l,h1,h2⟩ := h z hj hz'
            exact other l h1 h2
        · exact other j e hj
    have h1 := card_le_card sub
    rw [card_insert_of_notMem (by simp [hm])] at h1
    omega
  have dis : ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
    intro i j ij
    rw [disjoint_left]
    intro x hi hj
    refine key i _ (mv_last nice adm.sub (hf i) hi (hm i)) (by simp [mem_mv]) ?_
    intro z hz hz'
    have : z = x := by
      by_contra ne
      exact hz' (mem_mv.2 (Or.inr ⟨ne,hz⟩))
    exact ⟨j,ij.symm,this ▸ hj⟩
  refine ⟨fun i => mem_piv.2 ⟨hf i,hm i,fun h => key i _ h (mem_insert_self _ _) ?_⟩,dis,?_⟩
  · intro z hz hz'
    exact absurd (mem_insert_of_mem hz) hz'
  · have := adm.cov f hf
    rw [card_biUnion fun i _ j _ ij => dis i j ij] at hc this
    omega

/-- Every tight tuple that meets `S` also meets `M`. -/
def Guard (r s m : ℕ) (D S M : Fam) : Prop :=
  ∀ f : Fin r → Finset ℕ, (∀ i, f i ∈ D) → (∀ i, m ∉ f i) → m+1 ≤ #(univ.biUnion f) + s →
    (∃ i, f i ∈ S) → ∃ j, f j ∈ M

/-- Add `m` to the members in `S` and remove those in `M`. -/
def swap (m : ℕ) (D S M : Fam) : Fam := (D \ M) ∪ S.image (insert m)

lemma mem_swap : A ∈ swap m D S M ↔ (A ∈ D ∧ A ∉ M) ∨ ∃ F ∈ S, insert m F = A := by simp [swap]

lemma erase_mem_of_swap (nice : Nice (m+1) D) (hS : S ⊆ piv m D) (hA : A ∈ swap m D S M) :
    A.erase m ∈ D := by
  rcases mem_swap.1 hA with h | ⟨F,hF,rfl⟩
  · exact nice.down _ h.1 _ (erase_subset _ _)
  · have := mem_piv.1 (hS hF)
    rw [erase_insert this.2.1]
    exact this.1

/-- If the trace of a member of the new family is a removed pivot, that is impossible. -/
lemma swap_not (hS : S ⊆ piv m D) (hM : M ⊆ piv m D) (dis : Disjoint S M)
    (hA : A ∈ swap m D S M) : A.erase m ∉ M := by
  intro h
  rcases mem_swap.1 hA with h' | ⟨F,hF,rfl⟩
  · have hp := mem_piv.1 (hM h)
    by_cases e : m ∈ A
    · rw [insert_erase e] at hp
      exact hp.2.2 h'.1
    · rw [erase_eq_of_notMem e] at h
      exact h'.2 h
  · have := mem_piv.1 (hS hF)
    rw [erase_insert this.2.1] at h
    exact disjoint_left.1 dis hF h

lemma card_le_erase (f : Fin k → Finset ℕ) :
    #(univ.biUnion f) ≤ #(univ.biUnion fun i => (f i).erase m) + 1 := by
  refine le_trans (card_le_card (t := insert m (univ.biUnion fun i => (f i).erase m)) ?_)
    (card_insert_le _ _)
  intro z hz
  obtain ⟨j,-,hj⟩ := mem_biUnion.1 hz
  by_cases e : z = m
  · subst e; exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_biUnion.2 ⟨j,mem_univ _,mem_erase.2 ⟨e,hj⟩⟩)

lemma swap_sub (sub : ∀ A ∈ D, A ⊆ range (m+1)) (hS : S ⊆ piv m D) :
    ∀ A ∈ swap m D S M, A ⊆ range (m+1) := by
  intro A hA
  rcases mem_swap.1 hA with h | ⟨F,hF,rfl⟩
  · exact sub A h.1
  · exact insert_subset (by simp) (sub F (mem_piv.1 (hS hF)).1)

lemma swap_adm (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (hS : S ⊆ piv m D)
    (hM : M ⊆ piv m D) (dis : Disjoint S M) (g : Guard r s m D S M) :
    Adm r s (m+1) (swap m D S M) := by
  refine ⟨swap_sub adm.sub hS,fun f hf => ?_⟩
  by_contra hn
  have hc := card_le_erase (m := m) f
  have hD : ∀ i, (f i).erase m ∈ D := fun i => erase_mem_of_swap nice hS (hf i)
  have hm : ∀ i, m ∉ (f i).erase m := fun i => by simp
  have meets : ∃ i, (f i).erase m ∈ S := by
    by_contra h
    push Not at h
    refine hn (adm.cov f fun i => ?_)
    rcases mem_swap.1 (hf i) with h' | ⟨F,hF,e⟩
    · exact h'.1
    · refine absurd ?_ (h i)
      rw [← e, erase_insert (mem_piv.1 (hS hF)).2.1]
      exact hF
  obtain ⟨j,hj⟩ := g _ hD hm (by omega) meets
  exact swap_not hS hM dis (hf j) hj

lemma swap_down (nice : Nice (m+1) D) (sub : ∀ A ∈ D, A ⊆ range (m+1)) (hS : S ⊆ piv m D)
    (hM : M ⊆ piv m D) (dis : Disjoint S M) :
    ∀ A ∈ swap m D S M, ∀ B ⊆ A, B ∈ swap m D S M := by
  intro A hA B hB
  rw [mem_swap] at hA ⊢
  rcases hA with h | ⟨F,hF,rfl⟩
  · refine Or.inl ⟨nice.down _ h.1 _ hB,fun hBM => ?_⟩
    have hp := mem_piv.1 (hM hBM)
    by_cases e : m ∈ A
    · exact hp.2.2 (nice.down _ h.1 _ (insert_subset e hB))
    · exact h.2 (piv_max nice sub (hM hBM) h.1 e hB ▸ hBM)
  · have hp := mem_piv.1 (hS hF)
    by_cases e : B = insert m F
    · exact Or.inr ⟨F,hF,e.symm⟩
    left
    by_cases hm : m ∈ B
    · obtain ⟨x,hx,hx'⟩ := exists_of_ssubset (hB.ssubset_of_ne e)
      have xm : x ≠ m := fun h => hx' (h ▸ hm)
      have xF : x ∈ F := (mem_insert.1 hx).resolve_left xm
      refine ⟨nice.down _ (mv_last nice sub hp.1 xF hp.2.1) _ fun z hz => ?_,fun hBM =>
        (mem_piv.1 (hM hBM)).2.1 hm⟩
      rcases mem_insert.1 (hB hz) with rfl | hz'
      · simp [mem_mv]
      · exact mem_mv.2 (Or.inr ⟨fun h => hx' (h ▸ hz),hz'⟩)
    · have hBF : B ⊆ F := fun z hz => (mem_insert.1 (hB hz)).resolve_left fun h => hm (h ▸ hz)
      refine ⟨nice.down _ hp.1 _ hBF,fun hBM => ?_⟩
      have := piv_max nice sub (hM hBM) hp.1 hp.2.1 hBF
      exact disjoint_left.1 dis hF (this ▸ hBM)

lemma insert_inj_piv (hS : S ⊆ piv m D) : Set.InjOn (insert m) (S : Set (Finset ℕ)) := by
  intro F hF G hG h
  have h1 := (mem_piv.1 (hS hF)).2.1
  have h2 := (mem_piv.1 (hS hG)).2.1
  rw [← erase_insert h1, ← erase_insert h2]
  exact congrArg (fun A => A.erase m) h

lemma swap_disj (hS : S ⊆ piv m D) : Disjoint (D \ M) (S.image (insert m)) := by
  rw [disjoint_right]
  intro A hA hA'
  obtain ⟨F,hF,rfl⟩ := mem_image.1 hA
  exact (mem_piv.1 (hS hF)).2.2 (mem_sdiff.1 hA').1

lemma piv_subset : piv m D ⊆ D := filter_subset _ _

lemma swap_card (hS : S ⊆ piv m D) (hM : M ⊆ piv m D) : #(swap m D S M) + #M = #D + #S := by
  have h := card_sdiff_add_card_eq_card (hM.trans piv_subset)
  rw [swap, card_union_of_disjoint (swap_disj hS), card_image_of_injOn (insert_inj_piv hS)]
  omega

lemma swap_sum (hS : S ⊆ piv m D) (hM : M ⊆ piv m D) :
    ∑ A ∈ swap m D S M, #A + ∑ A ∈ M, #A = ∑ A ∈ D, #A + ∑ A ∈ S, (#A + 1) := by
  have h := sum_sdiff (f := fun A => #A) (hM.trans piv_subset)
  rw [swap, sum_union (swap_disj hS), sum_image (insert_inj_piv hS)]
  have : ∑ A ∈ S, #(insert m A) = ∑ A ∈ S, (#A + 1) :=
    sum_congr rfl fun A hA => card_insert_of_notMem (mem_piv.1 (hS hA)).2.1
  rw [this]
  omega

/-- The new family differs from the old one in few sets. -/
lemma swap_close : #(swap m D S M \ D) ≤ #S := by
  refine le_trans (card_le_card (t := S.image (insert m)) ?_) card_image_le
  intro A hA
  rw [mem_sdiff, mem_swap] at hA
  rcases hA with ⟨h | ⟨F,hF,rfl⟩,h'⟩
  · exact absurd h.1 h'
  · exact mem_image_of_mem _ hF

end IncompatibleIntersections
