module

public import IncompatibleIntersections.Pivot

/-!
# Projection along the last points

Ma's projection. Put `T = {p, ..., m}`. For each `V ⊆ T` we get an admissible family on
`range p`, and the sizes of these families add up to at least the size of `D`, up to a correction
that is expressed by the pivots.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s m p d : ℕ} {D : Fam} {F X V : Finset ℕ}

open Classical in
/-- The projected family for `V`. -/
noncomputable def proj (p m d : ℕ) (D : Fam) (V : Finset ℕ) : Fam :=
  (range p).powerset.filter fun X =>
    (d ≤ #X ∧ X ∪ (if V = ∅ then {m} else V) ∈ D) ∨
    (#X < d ∧ ∀ J ⊆ Ico p (m+1), Disjoint J V → #J + #X ≤ d → X ∪ J ∈ D)

lemma mem_proj : X ∈ proj p m d D V ↔ X ⊆ range p ∧
    ((d ≤ #X ∧ X ∪ (if V = ∅ then {m} else V) ∈ D) ∨
    (#X < d ∧ ∀ J ⊆ Ico p (m+1), Disjoint J V → #J + #X ≤ d → X ∪ J ∈ D)) := by
  simp [proj]

lemma disj_T (hX : X ⊆ range p) {J : Finset ℕ} (hJ : J ⊆ Ico p (m+1)) : Disjoint X J := by
  rw [disjoint_left]
  intro z h1 h2
  have a := mem_range.1 (hX h1)
  have b := (mem_Ico.1 (hJ h2)).1
  omega

/-- First part of the proof that the projections are admissible: the points of `T` can be
distributed until they are used up or all sets are large. -/
lemma distribute (Y : Fin r → Finset ℕ) (T W : Finset ℕ) (i₀ : Fin r) (hW : W ⊆ T)
    (h₀ : d ≤ #(Y i₀)) : ∃ J : Fin r → Finset ℕ, J i₀ = W ∧
      (∀ i, i ≠ i₀ → J i ⊆ T \ W ∧ (#(J i) + #(Y i) ≤ d ∨ J i = ∅)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      (T ⊆ univ.biUnion J ∨ ∀ i, d ≤ #(Y i) + #(J i)) := by
  classical
  let good : (Fin r → Finset ℕ) → Prop := fun J => J i₀ = W ∧
      (∀ i, i ≠ i₀ → J i ⊆ T \ W ∧ (#(J i) + #(Y i) ≤ d ∨ J i = ∅)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j))
  let S := (Fintype.piFinset fun _ : Fin r => T.powerset).filter good
  have start : (fun i => if i = i₀ then W else ∅) ∈ S := by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_,by simp,fun i hi => by simp [hi],?_⟩
    · by_cases e : i = i₀ <;> simp [e, hW]
    · intro i j ij
      by_cases e : i = i₀
      · have : j ≠ i₀ := fun h => ij (e.trans h.symm)
        simp [this]
      · simp [e]
  obtain ⟨J,hJ,mx⟩ := exists_max_image S (fun J => ∑ i, #(J i)) ⟨_,start⟩
  obtain ⟨h0,h1,h2,h3⟩ := mem_filter.1 hJ
  refine ⟨J,h1,h2,h3,?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨a,i,hi⟩ := hn
  obtain ⟨y,yT,hy⟩ := not_subset.1 a
  have hy' : ∀ j, y ∉ J j := fun j h => hy (mem_biUnion.2 ⟨j,mem_univ _,h⟩)
  have ii : i ≠ i₀ := by rintro rfl; omega
  have yW : y ∉ W := h1 ▸ hy' i₀
  have mem : Function.update J i (insert y (J i)) ∈ S := by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => ?_,?_,?_,?_⟩
    · by_cases e : j = i
      · subst e
        rw [Function.update_self, mem_powerset]
        exact insert_subset yT (mem_powerset.1 (Fintype.mem_piFinset.1 h0 j))
      · rw [Function.update_of_ne e]; exact Fintype.mem_piFinset.1 h0 j
    · rw [Function.update_of_ne ii.symm, h1]
    · intro j hj
      by_cases e : j = i
      · subst e
        rw [Function.update_self, card_insert_of_notMem (hy' j)]
        exact ⟨insert_subset (mem_sdiff.2 ⟨yT,yW⟩) (h2 j hj).1,Or.inl (by omega)⟩
      · rw [Function.update_of_ne e]; exact h2 j hj
    · intro a b ab
      by_cases e : a = i
      · subst e
        rw [Function.update_self, Function.update_of_ne ab.symm, disjoint_insert_left]
        exact ⟨hy' b,h3 a b ab⟩
      · by_cases e' : b = i
        · subst e'
          rw [Function.update_self, Function.update_of_ne e, disjoint_insert_right]
          exact ⟨hy' a,h3 a b ab⟩
        · rw [Function.update_of_ne e, Function.update_of_ne e']; exact h3 a b ab
  refine absurd (mx _ mem) (not_le.2 (sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩))
  · by_cases e : j = i
    · subst e
      rw [Function.update_self]; exact card_le_card (subset_insert _ _)
    · rw [Function.update_of_ne e]
  · rw [Function.update_self, card_insert_of_notMem (hy' i)]
    exact Nat.lt_succ_self _

/-- Second part: right shifts into `T` lead to a contradiction. -/
lemma spread (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (hd : r*d+s = m+1) (hp : p+r = m+1)
    {C : Finset ℕ} (hC : C ⊆ range p) (cC : p < #C + s) (Y : Fin r → Finset ℕ)
    (hY : ∀ i, Y i ∈ D) (cov : C ⊆ univ.biUnion Y)
    (dis : ∀ i j, i ≠ j → Disjoint (Y i ∩ Ico p (m+1)) (Y j ∩ Ico p (m+1)))
    (big : r*d < ∑ i, #(Y i)) : False := by
  classical
  set T := Ico p (m+1) with hT
  let good : (Fin r → Finset ℕ) → Prop := fun Y => C ⊆ univ.biUnion Y ∧
    (∀ i j, i ≠ j → Disjoint (Y i ∩ T) (Y j ∩ T)) ∧ r*d < ∑ i, #(Y i)
  let S := (Fintype.piFinset fun _ : Fin r => D).filter good
  obtain ⟨U,hU,mx⟩ := exists_max_image S (fun U => #(univ.biUnion U ∩ T))
    ⟨Y,mem_filter.2 ⟨Fintype.mem_piFinset.2 hY,cov,dis,big⟩⟩
  obtain ⟨h0,h1,h2,h3⟩ := mem_filter.1 hU
  have hU' : ∀ i, U i ∈ D := Fintype.mem_piFinset.1 h0
  have ac := adm.cov U hU'
  have cT : #T = r := by rw [hT, Nat.card_Ico]; omega
  by_cases full : T ⊆ univ.biUnion U
  · have := card_le_card (union_subset h1 full)
    rw [card_union_of_disjoint (disj_T hC subset_rfl), cT] at this
    omega
  obtain ⟨y,yT,hy⟩ := not_subset.1 full
  have hy' : ∀ j, y ∉ U j := fun j h => hy (mem_biUnion.2 ⟨j,mem_univ _,h⟩)
  have yT' := mem_Ico.1 yT
  by_cases pd : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  · rw [card_biUnion fun i _ j _ ij => pd i j ij] at ac
    omega
  push Not at pd
  obtain ⟨i,j,ij,nd⟩ := pd
  obtain ⟨x,xi,xj⟩ := not_disjoint_iff.1 nd
  have xT : x ∉ T := fun h =>
    disjoint_left.1 (h2 i j ij) (mem_inter.2 ⟨xi,h⟩) (mem_inter.2 ⟨xj,h⟩)
  have xm := mem_range.1 (adm.sub _ (hU' i) xi)
  have xp : x < p := by
    by_contra h
    exact xT (mem_Ico.2 ⟨by omega,xm⟩)
  have mD : mv x y (U i) ∈ D := nice.right _ (hU' i) x xi y (hy' i) (by omega) yT'.2
  have mem : Function.update U i (mv x y (U i)) ∈ S := by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun l => ?_,?_,?_,?_⟩
    · by_cases e : l = i
      · subst e; rwa [Function.update_self]
      · rw [Function.update_of_ne e]; exact hU' l
    · intro z hz
      obtain ⟨l,-,hl⟩ := mem_biUnion.1 (h1 hz)
      by_cases e : l = i
      · subst e
        by_cases zx : z = x
        · subst zx
          exact mem_biUnion.2 ⟨j,mem_univ _,by rwa [Function.update_of_ne ij.symm]⟩
        · exact mem_biUnion.2 ⟨l,mem_univ _,by
            rw [Function.update_self]; exact mem_mv.2 (Or.inr ⟨zx,hl⟩)⟩
      · exact mem_biUnion.2 ⟨l,mem_univ _,by rwa [Function.update_of_ne e]⟩
    · have key : ∀ b, b ≠ i → Disjoint (mv x y (U i) ∩ T) (U b ∩ T) := by
        intro b hb
        rw [disjoint_left]
        intro z hz hz'
        rw [mem_inter] at hz hz'
        rcases mem_mv.1 hz.1 with rfl | h
        · exact hy' b hz'.1
        · exact disjoint_left.1 (h2 i b hb.symm) (mem_inter.2 ⟨h.2,hz.2⟩) (mem_inter.2 hz')
      intro a b ab
      by_cases e : a = i
      · subst e
        rw [Function.update_self, Function.update_of_ne ab.symm]
        exact key b ab.symm
      · by_cases e' : b = i
        · subst e'
          rw [Function.update_self, Function.update_of_ne e]
          exact (key a e).symm
        · rw [Function.update_of_ne e, Function.update_of_ne e']; exact h2 a b ab
    · refine lt_of_lt_of_eq h3 (sum_congr rfl fun l _ => ?_)
      by_cases e : l = i
      · subst e; rw [Function.update_self, card_mv xi (hy' l)]
      · rw [Function.update_of_ne e]
  refine absurd (mx _ mem) (not_le.2 (card_lt_card ?_))
  refine ⟨fun z hz => ?_,fun h => ?_⟩
  · rw [mem_inter] at hz ⊢
    refine ⟨?_,hz.2⟩
    obtain ⟨l,-,hl⟩ := mem_biUnion.1 hz.1
    by_cases e : l = i
    · subst e
      refine mem_biUnion.2 ⟨l,mem_univ _,?_⟩
      rw [Function.update_self]
      exact mem_mv.2 (Or.inr ⟨fun e => xT (e ▸ hz.2),hl⟩)
    · exact mem_biUnion.2 ⟨l,mem_univ _,by rwa [Function.update_of_ne e]⟩
  · have : y ∈ univ.biUnion (Function.update U i (mv x y (U i))) ∩ T :=
      mem_inter.2 ⟨mem_biUnion.2 ⟨i,mem_univ _,by simp [mem_mv]⟩,yT⟩
    exact hy (mem_inter.1 (h this)).1

lemma proj_mem (nice : Nice (m+1) D) (hX : X ∈ proj p m d D V) : X ∈ D := by
  rcases (mem_proj.1 hX).2 with h | h
  · exact nice.down _ h.2 _ subset_union_left
  · simpa using h.2 ∅ (empty_subset _) (disjoint_empty_left _) (by simpa using h.1.le)

lemma proj_adm (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (hd : r*d+s = m+1) (hp : p+r = m+1)
    (hr : 1 ≤ r) (hV : V ⊆ Ico p (m+1)) : Adm r s p (proj p m d D V) := by
  refine ⟨fun A hA => (mem_proj.1 hA).1,fun X hX => ?_⟩
  by_contra hn
  have hX' := fun i => mem_proj.1 (hX i)
  have hC : univ.biUnion X ⊆ range p := biUnion_subset.2 fun i _ => (hX' i).1
  obtain ⟨i₀,h₀⟩ : ∃ i, d ≤ #(X i) := by
    by_contra h
    push Not at h
    have h1 : ∑ i, #(X i) + r ≤ r*d := by
      have : ∑ i : Fin r, (#(X i) + 1) ≤ ∑ _i : Fin r, d := sum_le_sum fun i _ => h i
      simpa [sum_add_distrib] using this
    have h2 : #(univ.biUnion X) ≤ ∑ i, #(X i) := card_biUnion_le
    omega
  set T := Ico p (m+1) with hT
  set W : Finset ℕ := if V = ∅ then {m} else V with hWd
  have hW : W ⊆ T := by
    rw [hWd]
    split_ifs
    · rw [singleton_subset_iff, hT, mem_Ico]; omega
    · exact hV
  have VW : V ⊆ W := by
    rw [hWd]
    split_ifs with h
    · rw [h]; exact empty_subset _
    · exact subset_rfl
  have Wne : 0 < #W := by
    rw [hWd]
    split_ifs with h
    · simp
    · exact card_pos.2 (ne_empty_iff_nonempty.1 h)
  obtain ⟨J,j0,j1,j2,j3⟩ := distribute X T W i₀ hW h₀
  have JT : ∀ i, J i ⊆ T := by
    intro i
    by_cases e : i = i₀
    · rw [e, j0]; exact hW
    · exact (j1 i e).1.trans sdiff_subset
  have inter : ∀ i, (X i ∪ J i) ∩ T = J i := by
    intro i
    rw [union_inter_distrib_right, inter_eq_left.2 (JT i),
      disjoint_iff_inter_eq_empty.1 (disj_T (hX' i).1 subset_rfl), empty_union]
  have mem : ∀ i, X i ∪ J i ∈ D := by
    intro i
    by_cases e : i = i₀
    · subst e
      rw [j0]
      rcases (hX' i).2 with h | h
      · exact h.2
      · omega
    · rcases (j1 i e).2 with h | h
      · rcases (hX' i).2 with h' | h'
        · have : J i = ∅ := card_eq_zero.1 (by omega)
          rw [this, union_empty]
          exact proj_mem nice (hX i)
        · exact h'.2 _ (JT i)
            ((disjoint_sdiff_self_left.mono_left (j1 i e).1).mono_right VW) h
      · rw [h, union_empty]; exact proj_mem nice (hX i)
  have cov : univ.biUnion X ⊆ univ.biUnion fun i => X i ∪ J i :=
    biUnion_mono fun i _ => subset_union_left
  have cT : #T = r := by rw [hT, Nat.card_Ico]; omega
  rcases j3 with h | h
  · have ac := adm.cov _ mem
    have : univ.biUnion X ∪ T ⊆ univ.biUnion fun i => X i ∪ J i :=
      union_subset cov (h.trans (biUnion_mono fun i _ => subset_union_right))
    have := card_le_card this
    rw [card_union_of_disjoint (disj_T hC subset_rfl), cT] at this
    omega
  · refine spread nice adm hd hp hC (by omega) _ mem cov (fun i j ij => ?_) ?_
    · rw [← hT, inter, inter]; exact j2 i j ij
    · have card : ∀ i, #(X i ∪ J i) = #(X i) + #(J i) := fun i =>
        card_union_of_disjoint (disj_T (hX' i).1 (JT i))
      calc r*d = ∑ _i : Fin r, d := by simp
        _ < ∑ i, #(X i ∪ J i) := by
          refine sum_lt_sum (fun i _ => by rw [card]; exact h i) ⟨i₀,mem_univ _,?_⟩
          rw [card, j0]
          omega

end IncompatibleIntersections
