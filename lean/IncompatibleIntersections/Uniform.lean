module

public import IncompatibleIntersections.Count

/-!
# Families whose pivots all have the same size

Ma's comparison of the pivots without and with a given point `z` of `T`, in the range where the
number `d` of points of a pivot is at least `s`.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s m p d z k : ℕ} {D : Fam} {F W : Finset ℕ}

/-- Exchanges never increase the family. -/
def Balanced (r s m : ℕ) (D : Fam) : Prop :=
  ∀ S M : Fam, S ⊆ piv m D → M ⊆ piv m D → Disjoint S M → Guard r s m D S M → #S ≤ #M

/-- The points of `F` that cannot be swapped for `z`. -/
def fail (p m d z : ℕ) (D : Fam) (F : Finset ℕ) : Finset ℕ :=
  F.filter fun x => mv x z F ∉ mid p m d D

/-- The points outside `W` for which `z` cannot be swapped. -/
def back (p m z : ℕ) (D : Fam) (W : Finset ℕ) : Finset ℕ :=
  (range p \ W).filter fun y => mv z y W ∉ low p m D

lemma fail_mem (nice : Nice (m+1) D) (size : ∀ F ∈ piv m D, #F = d) (hz : z ∈ Ico p m)
    (hF : F ∈ low p m D) {x : ℕ} (hx : x ∈ fail p m d z D F) : insert m (mv x z F) ∈ D := by
  obtain ⟨h1,h2⟩ := mem_filter.1 hF
  obtain ⟨h3,h4⟩ := mem_filter.1 hx
  obtain ⟨a,b⟩ := mem_Ico.1 hz
  have hp := mem_piv.1 h1
  have xp := mem_range.1 (h2 h3)
  have zF : z ∉ F := fun h => by have := mem_range.1 (h2 h); omega
  have pF : p ∉ F := fun h => by have := mem_range.1 (h2 h); omega
  by_contra hn
  have core : mv x z F ∩ range p = F.erase x := by
    ext w
    simp only [mem_inter, mem_mv, mem_range, mem_erase]
    constructor
    · rintro ⟨rfl | h,h'⟩
      · omega
      · exact h
    · intro h
      exact ⟨Or.inr h,mem_range.1 (h2 h.2)⟩
  have pv : mv x z F ∈ piv m D := by
    refine mem_piv.2 ⟨nice.right F hp.1 x h3 z zF (by omega) (by omega),fun h => ?_,hn⟩
    rcases mem_mv.1 h with h | h
    · omega
    · exact hp.2.1 h.2
  refine h4 (mem_filter.2 ⟨mem_filter.2 ⟨pv,fun h => ?_⟩,?_,?_⟩)
  · have := mem_range.1 (h (mem_mv.2 (Or.inl rfl)))
    omega
  · rw [core, card_erase_of_mem h3, size F h1]
    have := card_pos.2 ⟨x,h3⟩
    rw [size F h1] at this
    omega
  · rw [core]
    exact nice.right F hp.1 x h3 p pF xp (by omega)

lemma fail_guard (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (size : ∀ F ∈ piv m D, #F = d)
    (hz : z ∈ Ico p m) (k : ℕ) :
    Guard r s m D ((low p m D).filter fun F => k < #(fail p m d z D F))
      (((high p m D \ mid p m d D).filter fun W => z ∈ W) ∪
        ((mid p m d D).filter fun W => z ∈ W ∧ k < #(back p m z D W))) := by
  rintro f hf hm hc ⟨i,hi⟩
  obtain ⟨h1,h2⟩ := mem_filter.1 hi
  obtain ⟨a,b⟩ := mem_Ico.1 hz
  obtain ⟨pv,dis,-⟩ := tight nice adm hf hm hc
  have Fp := (mem_filter.1 h1).2
  have zF : z ∉ f i := fun h => by have := mem_range.1 (Fp h); omega
  obtain ⟨x,hx⟩ := card_pos.1 (Nat.zero_lt_of_lt h2)
  have xF := (mem_filter.1 hx).1
  -- some entry contains `z`
  have ex : ∃ j, z ∈ f j := by
    by_contra hn
    push Not at hn
    have ac := adm.cov (Function.update f i (insert m (mv x z (f i)))) fun l => by
      by_cases e : l = i
      · subst e; rw [Function.update_self]; exact fail_mem nice size hz h1 hx
      · rw [Function.update_of_ne e]; exact hf l
    have sub : insert m (insert z ((univ.biUnion f).erase x)) ⊆
        univ.biUnion (Function.update f i (insert m (mv x z (f i)))) := by
      intro w hw
      by_cases e : w = m ∨ w = z
      · refine mem_biUnion.2 ⟨i,mem_univ _,?_⟩
        rw [Function.update_self]
        rcases e with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_mv.2 (Or.inl rfl))
      push Not at e
      have hw := (mem_insert.1 ((mem_insert.1 hw).resolve_left e.1)).resolve_left e.2
      obtain ⟨wx,hw⟩ := mem_erase.1 hw
      obtain ⟨l,-,hl⟩ := mem_biUnion.1 hw
      refine mem_biUnion.2 ⟨l,mem_univ _,?_⟩
      by_cases e' : l = i
      · subst e'
        rw [Function.update_self]
        exact mem_insert_of_mem (mem_mv.2 (Or.inr ⟨wx,hl⟩))
      · rwa [Function.update_of_ne e']
    have := card_le_card sub
    have xU : x ∈ univ.biUnion f := mem_biUnion.2 ⟨i,mem_univ _,xF⟩
    rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem xU] at this
    · have := card_pos.2 ⟨x,xU⟩
      omega
    · intro h
      obtain ⟨l,-,hl⟩ := mem_biUnion.1 (mem_erase.1 h).2
      exact hn l hl
    · intro h
      rcases mem_insert.1 h with h | h
      · omega
      · obtain ⟨l,-,hl⟩ := mem_biUnion.1 (mem_erase.1 h).2
        exact hm l hl
  obtain ⟨j,hj⟩ := ex
  have ij : i ≠ j := by rintro rfl; exact zF hj
  have hh : f j ∈ high p m D := mem_filter.2 ⟨pv j,fun h => by have := mem_range.1 (h hj); omega⟩
  refine ⟨j,?_⟩
  by_cases hmid : f j ∈ mid p m d D
  · refine mem_union_right _ (mem_filter.2 ⟨hmid,hj,lt_of_lt_of_le h2 (card_le_card ?_)⟩)
    intro y hy
    have yF := (mem_filter.1 hy).1
    have yp := mem_range.1 (Fp yF)
    have yW : y ∉ f j := disjoint_left.1 (dis i j ij) yF
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨Fp yF,yW⟩,fun hlow => ?_⟩
    have ac := adm.cov (Function.update (Function.update f i (insert m (mv y z (f i)))) j
        (mv z y (f j))) fun l => by
      by_cases e : l = j
      · subst e; rw [Function.update_self]; exact (mem_piv.1 (mem_filter.1 hlow).1).1
      rw [Function.update_of_ne e]
      by_cases e : l = i
      · subst e; rw [Function.update_self]; exact fail_mem nice size hz h1 hy
      · rw [Function.update_of_ne e]; exact hf l
    have sub : insert m (univ.biUnion f) ⊆ univ.biUnion (Function.update (Function.update f i
        (insert m (mv y z (f i)))) j (mv z y (f j))) := by
      intro w hw
      have inI : w ∈ insert m (mv y z (f i)) → w ∈ univ.biUnion (Function.update
          (Function.update f i (insert m (mv y z (f i)))) j (mv z y (f j))) := by
        intro h
        refine mem_biUnion.2 ⟨i,mem_univ _,?_⟩
        rwa [Function.update_of_ne ij, Function.update_self]
      have inJ : w ∈ mv z y (f j) → w ∈ univ.biUnion (Function.update
          (Function.update f i (insert m (mv y z (f i)))) j (mv z y (f j))) := by
        intro h
        refine mem_biUnion.2 ⟨j,mem_univ _,?_⟩
        rwa [Function.update_self]
      by_cases e : w = m
      · exact inI (by rw [e]; exact mem_insert_self _ _)
      obtain ⟨l,-,hl⟩ := mem_biUnion.1 ((mem_insert.1 hw).resolve_left e)
      by_cases e1 : l = i
      · subst e1
        by_cases e2 : w = y
        · exact inJ (mem_mv.2 (Or.inl e2))
        · exact inI (mem_insert_of_mem (mem_mv.2 (Or.inr ⟨e2,hl⟩)))
      by_cases e1' : l = j
      · subst e1'
        by_cases e2 : w = z
        · exact inI (mem_insert_of_mem (mem_mv.2 (Or.inl e2)))
        · exact inJ (mem_mv.2 (Or.inr ⟨e2,hl⟩))
      refine mem_biUnion.2 ⟨l,mem_univ _,?_⟩
      rwa [Function.update_of_ne e1', Function.update_of_ne e1]
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [hm])] at this
    omega
  · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hh,hmid⟩,hj⟩)

lemma sum_levels {α : Type*} (A : Finset α) (g : α → ℕ) (d : ℕ) :
    ∑ k ∈ range d, #(A.filter fun a => k < g a) = ∑ a ∈ A, min d (g a) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter]
  have : (range d).filter (fun k => k < g a) = range (min d (g a)) := by
    ext k; simp
  rw [this, card_range]

/-- Successful swaps, counted in two ways. -/
lemma swaps (hz : z ∈ Ico p m) :
    ∑ F ∈ low p m D, #(F.filter fun x => mv x z F ∈ mid p m d D) =
      ∑ W ∈ (mid p m d D).filter fun W => z ∈ W,
        #((range p \ W).filter fun y => mv z y W ∈ low p m D) := by
  have hz' := mem_Ico.1 hz
  rw [← card_sigma, ← card_sigma]
  have low' : ∀ F ∈ low p m D, z ∉ F := fun F hF h => by
    have := mem_range.1 ((mem_filter.1 hF).2 h); omega
  refine card_bij (fun a _ => ⟨mv a.2 z a.1,a.2⟩) ?_ ?_ ?_
  · rintro ⟨F,x⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.1 h
    obtain ⟨h2,h3⟩ := mem_filter.1 h2
    dsimp only at h1 h2 h3 ⊢
    have xp := (mem_filter.1 h1).2 h2
    have xz : x ≠ z := by have := mem_range.1 xp; omega
    refine mem_sigma.2 ⟨mem_filter.2 ⟨h3,mem_mv.2 (Or.inl rfl)⟩,mem_filter.2
      ⟨mem_sdiff.2 ⟨xp,by simp [mem_mv, xz]⟩,?_⟩⟩
    dsimp only
    rwa [mv_mv h2 (low' F h1)]
  · rintro ⟨F,x⟩ h ⟨G,y⟩ h' e
    obtain ⟨h1,h2⟩ := mem_sigma.1 h
    obtain ⟨g1,g2⟩ := mem_sigma.1 h'
    have h2 := (mem_filter.1 h2).1
    have g2 := (mem_filter.1 g2).1
    dsimp only at h1 h2 g1 g2 e
    obtain ⟨e1,e2⟩ := Sigma.mk.inj_iff.1 e
    have e2 := eq_of_heq e2
    subst e2
    rw [← mv_mv h2 (low' F h1), e1, mv_mv g2 (low' G g1)]
  · rintro ⟨W,y⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.1 h
    obtain ⟨h1,h3⟩ := mem_filter.1 h1
    obtain ⟨h2,h4⟩ := mem_filter.1 h2
    obtain ⟨h2,h5⟩ := mem_sdiff.1 h2
    dsimp only at h1 h2 h3 h4 h5
    have back := mv_mv h3 h5
    exact ⟨⟨mv z y W,y⟩,mem_sigma.2 ⟨h4,mem_filter.2 ⟨mem_mv.2 (Or.inl rfl),by
      dsimp only; rwa [back]⟩⟩,by dsimp only; rw [back]⟩

/-- The comparison for one point `z`. -/
theorem compare (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (size : ∀ F ∈ piv m D, #F = d)
    (bal : Balanced r s m D) (hz : z ∈ Ico p m) {κ : ℕ} (hκ : κ + d = p + 1) :
    d * #(low p m D) ≤ d * #((high p m D \ mid p m d D).filter fun W => z ∈ W) +
      κ * #((mid p m d D).filter fun W => z ∈ W) := by
  have hz' := mem_Ico.1 hz
  set R := (high p m D \ mid p m d D).filter fun W => z ∈ W with hR
  set A := (mid p m d D).filter fun W => z ∈ W with hA
  have lowp : low p m D ⊆ piv m D := filter_subset _ _
  have highp : high p m D ⊆ piv m D := filter_subset _ _
  have midh : mid p m d D ⊆ high p m D := filter_subset _ _
  have exch : ∀ k, #((low p m D).filter fun F => k < #(fail p m d z D F)) ≤
      #R + #(A.filter fun W => k < #(back p m z D W)) := by
    intro k
    refine (bal _ _ ((filter_subset _ _).trans lowp) (union_subset ?_ ?_) ?_
      (fail_guard nice adm size hz k)).trans ?_
    · exact (filter_subset _ _).trans (sdiff_subset.trans highp)
    · exact (filter_subset _ _).trans (midh.trans highp)
    · rw [disjoint_left]
      intro F h1 h2
      have h1 := (mem_filter.1 (mem_filter.1 h1).1).2
      have : z ∈ F := by
        rcases mem_union.1 h2 with h | h
        · exact (mem_filter.1 h).2
        · exact (mem_filter.1 h).2.1
      have := mem_range.1 (h1 this)
      omega
    · refine (card_union_le _ _).trans (Nat.add_le_add_left (le_of_eq ?_) _)
      rw [hA, filter_filter]
  have total := sum_le_sum fun k (_ : k ∈ range d) => exch k
  rw [sum_add_distrib, sum_levels, sum_levels, sum_const, card_range, smul_eq_mul] at total
  have e1 : ∑ F ∈ low p m D, min d #(fail p m d z D F) +
      ∑ F ∈ low p m D, #(F.filter fun x => mv x z F ∈ mid p m d D) = d * #(low p m D) := by
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun F hF => ?_
    have h1 := size F (lowp hF)
    have h2 := card_filter_add_card_filter_not (s := F) (fun x => mv x z F ∈ mid p m d D)
    have h3 : #(fail p m d z D F) ≤ d := h1 ▸ card_le_card (filter_subset _ _)
    rw [min_eq_right h3, fail]
    omega
  have e2 : ∑ W ∈ A, #(back p m z D W) +
      ∑ W ∈ A, #((range p \ W).filter fun y => mv z y W ∈ low p m D) = κ * #A := by
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun W hW => ?_
    have h1 := (mem_filter.1 (mem_filter.1 hW).1).2.1
    have h2 := card_filter_add_card_filter_not (s := range p \ W)
      (fun y => mv z y W ∈ low p m D)
    have h3 := card_sdiff_add_card_inter (range p) W
    rw [inter_comm, card_range] at h3
    rw [back]
    omega
  have e3 := swaps (D := D) (d := d) hz
  rw [← hA] at e3
  have e4 : ∑ W ∈ A, min d #(back p m z D W) ≤ ∑ W ∈ A, #(back p m z D W) :=
    sum_le_sum fun _ _ => min_le_right _ _
  omega

/-- Each pivot in `mid` has exactly one point in `T`. -/
lemma sum_mid (sub : ∀ A ∈ D, A ⊆ range (m+1)) (size : ∀ F ∈ piv m D, #F = d) :
    ∑ z ∈ Ico p m, #((mid p m d D).filter fun W => z ∈ W) = #(mid p m d D) := by
  simp only [card_filter (fun W => _ ∈ W)]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun W hW => ?_
  rw [← card_filter]
  obtain ⟨h1,h2,-⟩ := mem_filter.1 hW
  have h3 := (mem_filter.1 h1).1
  have h4 := mem_piv.1 h3
  have h5 := congrArg card (core_union (p := p) (sub W h4.1))
  rw [card_union_of_disjoint (disj_T inter_subset_right inter_subset_right), size W h3] at h5
  have : (Ico p m).filter (fun z => z ∈ W) = W ∩ Ico p (m+1) := by
    ext z
    have : z ∈ W → z ≠ m := fun h e => h4.2.1 (e ▸ h)
    simp only [mem_filter, mem_inter, mem_Ico]
    constructor
    · rintro ⟨h,h'⟩; exact ⟨h',by omega⟩
    · rintro ⟨h,h'⟩; have := this h; exact ⟨by omega,h⟩
  rw [this]
  omega

/-- If the projections are not larger than `D`, then there are as many pivots inside `range p` as
pivots that contain any given point `z`, and no others. -/
theorem uniform (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (hr : 3 ≤ r) (hd : r*d+s = m+1)
    (hp : p+r = m+1) (ds : s ≤ d) (d1 : 1 ≤ d) (size : ∀ F ∈ piv m D, #F = d)
    (bal : Balanced r s m D)
    (small : ∑ V ∈ (Ico p (m+1)).powerset, #(proj p m d D V) ≤ #D) :
    #(high p m D) ≤ #(low p m D) ∧
      ∀ z ∈ Ico p m, #(low p m D) ≤ #((high p m D).filter fun W => z ∈ W) := by
  obtain ⟨b,rfl⟩ : ∃ b, r = b+1 := ⟨r-1,by omega⟩
  have pc := proj_card (p := p) nice adm.sub (by omega) size
  have mc := mid_card (p := p) adm.sub size
  have bb : m - p = b := by omega
  rw [bb] at mc
  have hmul : (b+1)*d = b*d+d := by ring
  have bd : d ≤ b*d := Nat.le_mul_of_pos_left d (by omega)
  have bd' : b ≤ b*d := Nat.le_mul_of_pos_right b d1
  obtain ⟨κ,hκ⟩ : ∃ κ, κ + d = p + 1 := ⟨p+1-d,by rw [hmul] at hd; omega⟩
  have cmp := fun z hz => compare nice adm size bal (z := z) hz hκ
  have midh : mid p m d D ⊆ high p m D := filter_subset _ _
  have e1 := card_sdiff_add_card_eq_card midh
  have mz : #(mid p m d D) = 0 := by
    by_contra hn
    have total := sum_le_sum cmp
    rw [sum_const, Nat.card_Ico, bb, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_mid adm.sub size, smul_eq_mul] at total
    have h2 : ∑ z ∈ Ico p m, #((high p m D \ mid p m d D).filter fun W => z ∈ W) ≤
        b * #(high p m D \ mid p m d D) := by
      calc _ ≤ ∑ _z ∈ Ico p m, #(high p m D \ mid p m d D) :=
            sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
        _ = _ := by rw [sum_const, Nat.card_Ico, bb, smul_eq_mul]
    have h3 := Nat.mul_le_mul_left d h2
    have h4 : κ < b*d + d := by rw [hmul] at hd; omega
    have h5 := Nat.mul_lt_mul_of_pos_right h4 (Nat.pos_of_ne_zero hn)
    have h6 := Nat.mul_le_mul_left (b*d) (show #(high p m D \ mid p m d D) + #(mid p m d D) +
      #((mid p m d D).image fun F => F ∩ range p) ≤ #(low p m D) by omega)
    have h7 := Nat.mul_le_mul_left d mc
    nlinarith
  refine ⟨by omega,fun z hz => ?_⟩
  have := cmp z hz
  have m0 : (mid p m d D) = ∅ := card_eq_zero.1 mz
  rw [m0, filter_empty, card_empty, mul_zero, add_zero, sdiff_empty] at this
  exact Nat.le_of_mul_le_mul_left this (by omega)

end IncompatibleIntersections
