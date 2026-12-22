module

public import IncompatibleIntersections.Project

/-!
# Counting the projected sets
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s m p d : ℕ} {D : Fam} {F X V : Finset ℕ}

/-- Pivots without points in `T`. -/
def low (p m : ℕ) (D : Fam) : Fam := (piv m D).filter fun F => F ⊆ range p

/-- Pivots that meet `T`. -/
def high (p m : ℕ) (D : Fam) : Fam := (piv m D).filter fun F => ¬ F ⊆ range p

/-- Pivots with exactly one point in `T` whose core can be extended by every point of `T`. -/
def mid (p m d : ℕ) (D : Fam) : Fam := (high p m D).filter fun F =>
  #(F ∩ range p) + 1 = d ∧ insert p (F ∩ range p) ∈ D

lemma low_add_high : #(low p m D) + #(high p m D) = #(piv m D) := by
  simpa [low, high] using card_filter_add_card_filter_not (s := piv m D) (fun F => F ⊆ range p)

lemma ground (hp : p ≤ m+1) : range (m+1) = range p ∪ Ico p (m+1) := by
  ext z; simp only [mem_range, mem_union, mem_Ico]; omega

lemma core_union (hF : F ⊆ range (m+1)) : (F ∩ range p) ∪ (F ∩ Ico p (m+1)) = F := by
  ext z
  have := fun h : z ∈ F => mem_range.1 (hF h)
  simp only [mem_union, mem_inter, mem_range, mem_Ico]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    have := this h
    by_cases e : z < p
    · exact Or.inl ⟨h,e⟩
    · exact Or.inr ⟨h,by omega,this⟩

lemma core_of_union (hX : X ⊆ range p) {J : Finset ℕ} (hJ : J ⊆ Ico p (m+1)) :
    (X ∪ J) ∩ range p = X ∧ (X ∪ J) ∩ Ico p (m+1) = J := by
  have h1 := disj_T hX (m := m) subset_rfl
  have h2 := disj_T (m := m) (p := p) subset_rfl hJ
  constructor
  · rw [union_inter_distrib_right, inter_eq_left.2 hX, disjoint_iff_inter_eq_empty.1 h2.symm,
      union_empty]
  · rw [union_inter_distrib_right, inter_eq_left.2 hJ, disjoint_iff_inter_eq_empty.1 h1,
      empty_union]

/-- The size of a family, sorted by cores. -/
lemma card_by_core (sub : ∀ A ∈ D, A ⊆ range (m+1)) :
    #D = ∑ X ∈ (range p).powerset, #((Ico p (m+1)).powerset.filter fun J => X ∪ J ∈ D) := by
  rw [card_eq_sum_card_fiberwise (f := fun A => A ∩ range p) (t := (range p).powerset)
    (fun A _ => by simp)]
  refine sum_congr rfl fun X hX => ?_
  rw [mem_powerset] at hX
  refine card_bij (fun A _ => A ∩ Ico p (m+1)) ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1,h2⟩ := mem_filter.1 hA
    refine mem_filter.2 ⟨mem_powerset.2 inter_subset_right,?_⟩
    rw [← h2, core_union (sub A h1)]
    exact h1
  · intro A hA B hB h
    obtain ⟨h1,h2⟩ := mem_filter.1 hA
    obtain ⟨h3,h4⟩ := mem_filter.1 hB
    have h : A ∩ Ico p (m+1) = B ∩ Ico p (m+1) := h
    rw [← core_union (p := p) (sub A h1), ← core_union (p := p) (sub B h3), h, h2, h4]
  · intro J hJ
    obtain ⟨h1,h2⟩ := mem_filter.1 hJ
    have := core_of_union hX (mem_powerset.1 h1)
    exact ⟨X ∪ J,mem_filter.2 ⟨h2,this.1⟩,this.2⟩

/-- Cores with at least `d` points. -/
lemma large_core (hm : m ∈ Ico p (m+1)) (hX : X ⊆ range p) (hd : d ≤ #X) :
    #((Ico p (m+1)).powerset.filter fun J => X ∪ J ∈ D) ≤
      #((Ico p (m+1)).powerset.filter fun V => X ∈ proj p m d D V) +
        #((low p m D).filter fun F => F = X) := by
  classical
  by_cases hP : X ∈ low p m D
  · have : (low p m D).filter (fun F => F = X) = {X} := by
      ext F; simp only [mem_filter, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hP,rfl⟩
    rw [this, card_singleton]
    refine le_trans (card_le_card (t := insert ∅ _) ?_) (card_insert_le _ _)
    intro J hJ
    obtain ⟨h1,h2⟩ := mem_filter.1 hJ
    by_cases e : J = ∅
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨h1,mem_proj.2 ⟨hX,Or.inl ⟨hd,by simpa [e] using h2⟩⟩⟩)
  · refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
    intro J hJ
    obtain ⟨h1,h2⟩ := mem_filter.1 hJ
    refine mem_filter.2 ⟨h1,mem_proj.2 ⟨hX,Or.inl ⟨hd,?_⟩⟩⟩
    by_cases e : J = ∅
    · subst e
      rw [union_empty] at h2
      by_contra h
      refine hP (mem_filter.2 ⟨mem_piv.2 ⟨h2,fun h' => ?_,fun h' => h ?_⟩,hX⟩)
      · have := mem_range.1 (hX h')
        have := (mem_Ico.1 hm).1
        omega
      · simpa [union_comm] using h'
    · simpa [e] using h2

/-- Cores with fewer than `d` points. -/
lemma small_core (nice : Nice (m+1) D) (sub : ∀ A ∈ D, A ⊆ range (m+1)) (hr : p+3 ≤ m+1)
    (size : ∀ F ∈ piv m D, #F = d) (hX : X ⊆ range p) (hd : #X < d) :
    #((Ico p (m+1)).powerset.filter fun J => X ∪ J ∈ D) +
      #((high p m D).filter fun F => F ∩ range p = X) +
      #(((mid p m d D).image fun F => F ∩ range p).filter fun Y => Y = X) ≤
      #((Ico p (m+1)).powerset.filter fun V => X ∈ proj p m d D V) := by
  classical
  set T := Ico p (m+1) with hT
  have mT : m ∈ T := mem_Ico.2 ⟨by omega,by omega⟩
  -- the good sets
  let good := T.powerset.filter fun J => ∀ J' ⊆ J, #J' + #X ≤ d → X ∪ J' ∈ D
  have e1 : #(T.powerset.filter fun V => X ∈ proj p m d D V) = #good := by
    refine card_bij (fun V _ => T \ V) ?_ ?_ ?_
    · intro V hV
      obtain ⟨h1,h2⟩ := mem_filter.1 hV
      refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset,fun J hJ hc => ?_⟩
      rcases (mem_proj.1 h2).2 with h | h
      · omega
      · exact h.2 J (hJ.trans sdiff_subset) (disjoint_sdiff_self_left.mono_left hJ) hc
    · intro V hV U hU h
      have a := mem_powerset.1 (mem_filter.1 hV).1
      have b := mem_powerset.1 (mem_filter.1 hU).1
      have h : T \ V = T \ U := h
      rw [← Finset.sdiff_sdiff_eq_self a, ← Finset.sdiff_sdiff_eq_self b, h]
    · intro J hJ
      obtain ⟨h1,h2⟩ := mem_filter.1 hJ
      have a := mem_powerset.1 h1
      refine ⟨T \ J,mem_filter.2 ⟨mem_powerset.2 sdiff_subset,mem_proj.2 ⟨hX,Or.inr ⟨hd,?_⟩⟩⟩,
        Finset.sdiff_sdiff_eq_self a⟩
      intro J' hJ' dis hc
      refine h2 J' (fun z hz => ?_) hc
      by_contra hn
      exact disjoint_left.1 dis hz (mem_sdiff.2 ⟨hJ' hz,hn⟩)
  rw [e1]
  -- pivots with core `X`
  have hF : ∀ F ∈ (high p m D).filter (fun F => F ∩ range p = X),
      F ∈ piv m D ∧ X ∪ (F ∩ T) = F ∧ m ∉ F ∩ T ∧ #(F ∩ T) + #X = d := by
    intro F hF
    obtain ⟨h1,h2⟩ := mem_filter.1 hF
    have h3 := (mem_filter.1 h1).1
    have h4 := mem_piv.1 h3
    have h5 : F ∩ range p ∪ F ∩ T = F := core_union (p := p) (sub F h4.1)
    rw [h2] at h5
    refine ⟨h3,h5,fun h => h4.2.1 (mem_inter.1 h).1,?_⟩
    have h6 : Disjoint X (F ∩ T) := disj_T hX inter_subset_right
    have := congrArg card h5
    rw [card_union_of_disjoint h6, size F h3] at this
    omega
  have bad : ∀ F ∈ (high p m D).filter (fun F => F ∩ range p = X),
      ∀ J, insert m (F ∩ T) ⊆ J → X ∪ J ∉ D := by
    intro F h J hJ hD
    obtain ⟨h1,h2,-,-⟩ := hF F h
    refine (mem_piv.1 h1).2.2 (nice.down _ hD _ ?_)
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_union_right _ (hJ (mem_insert_self _ _))
    · rw [← h2] at hz
      rcases mem_union.1 hz with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (hJ (mem_insert_of_mem h))
  let A := T.powerset.filter fun J => X ∪ J ∈ D
  let B := ((high p m D).filter fun F => F ∩ range p = X).image fun F => insert m (F ∩ T)
  let C : Fam := if (((mid p m d D).image fun F => F ∩ range p).filter fun Y => Y = X).Nonempty
    then {T} else ∅
  have cB : #B = #((high p m D).filter fun F => F ∩ range p = X) := by
    refine card_image_of_injOn ?_
    intro F h1 G h2 h
    have a := hF F h1
    have b := hF G h2
    have h : insert m (F ∩ T) = insert m (G ∩ T) := h
    have : F ∩ T = G ∩ T := by
      rw [← erase_insert a.2.2.1, ← erase_insert b.2.2.1, h]
    rw [← a.2.1, ← b.2.1, this]
  have cC : #(((mid p m d D).image fun F => F ∩ range p).filter fun Y => Y = X) ≤ #C := by
    by_cases h : (((mid p m d D).image fun F => F ∩ range p).filter fun Y => Y = X).Nonempty
    · have : #C = 1 := by simp only [C, h, ite_true, card_singleton]
      rw [this, card_le_one]
      intro a ha b hb
      rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
    · rw [not_nonempty_iff_eq_empty.1 h]; simp
  have hC : ∀ J ∈ C, J = T ∧ ∃ F ∈ (high p m D).filter (fun F => F ∩ range p = X),
      #X + 1 = d ∧ insert p X ∈ D := by
    intro J hJ
    by_cases h : (((mid p m d D).image fun F => F ∩ range p).filter fun Y => Y = X).Nonempty
    · simp only [C, h, ite_true, mem_singleton] at hJ
      refine ⟨hJ,?_⟩
      obtain ⟨Y,hY⟩ := h
      obtain ⟨h1,rfl⟩ := mem_filter.1 hY
      obtain ⟨F,h2,h3⟩ := mem_image.1 h1
      obtain ⟨h4,h5,h6⟩ := mem_filter.1 h2
      have h3 : F ∩ range p = Y := h3
      rw [h3] at h5 h6
      exact ⟨F,mem_filter.2 ⟨h4,h3⟩,h5,h6⟩
    · simp [C, h] at hJ
  have dAB : Disjoint A B := by
    rw [disjoint_right]
    intro J hJ hA
    obtain ⟨F,h1,rfl⟩ := mem_image.1 hJ
    exact bad F h1 _ subset_rfl (mem_filter.1 hA).2
  have dABC : Disjoint (A ∪ B) C := by
    rw [disjoint_right]
    intro J hJ h
    obtain ⟨rfl,F,h1,h2,h3⟩ := hC J hJ
    rcases mem_union.1 h with h | h
    · refine bad F h1 T (insert_subset mT inter_subset_right) (mem_filter.1 h).2
    · obtain ⟨G,g1,g2⟩ := mem_image.1 h
      have g3 := hF G g1
      have g2 : insert m (G ∩ T) = T := g2
      have := congrArg card g2
      rw [card_insert_of_notMem g3.2.2.1, hT, Nat.card_Ico, ← hT] at this
      omega
  calc _ ≤ #A + #B + #C := by rw [cB]; exact Nat.add_le_add_left cC _
    _ = #(A ∪ B ∪ C) := by rw [card_union_of_disjoint dABC, card_union_of_disjoint dAB]
    _ ≤ #good := card_le_card ?_
  intro J hJ
  rcases mem_union.1 hJ with hJ | hJ
  · rcases mem_union.1 hJ with hJ | hJ
    · obtain ⟨h1,h2⟩ := mem_filter.1 hJ
      exact mem_filter.2 ⟨h1,fun J' hJ' _ => nice.down _ h2 _ (union_subset_union_right hJ')⟩
    · obtain ⟨F,h1,rfl⟩ := mem_image.1 hJ
      obtain ⟨a1,a2,a3,a4⟩ := hF F h1
      have aD := (mem_piv.1 a1).1
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset mT inter_subset_right),fun J' hJ' hc => ?_⟩
      by_cases hm : m ∈ J'
      · have : ¬ F ∩ T ⊆ J' := by
          intro h
          have := card_le_card (insert_subset hm h)
          rw [card_insert_of_notMem a3] at this
          omega
        obtain ⟨y,y1,y2⟩ := not_subset.1 this
        refine nice.down _ (mv_last nice sub aD (mem_inter.1 y1).1 (mem_piv.1 a1).2.1) _ ?_
        intro z hz
        by_cases zm : z = m
        · rw [zm]; simp [mem_mv]
        refine mem_mv.2 (Or.inr ⟨?_,?_⟩)
        · rintro rfl
          rcases mem_union.1 hz with h | h
          · exact disjoint_left.1 (disj_T hX (subset_refl T)) h (mem_inter.1 y1).2
          · exact y2 h
        · rw [← a2]
          rcases mem_union.1 hz with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ ((mem_insert.1 (hJ' h)).resolve_left zm)
      · refine nice.down _ aD _ ?_
        rw [← a2]
        exact union_subset_union_right fun z hz =>
          (mem_insert.1 (hJ' hz)).resolve_left fun h => hm (h ▸ hz)
  · obtain ⟨rfl,F,h1,h2,h3⟩ := hC J hJ
    refine mem_filter.2 ⟨mem_powerset.2 subset_rfl,fun J' hJ' hc => ?_⟩
    have pX : p ∉ X := fun h => by simpa using hX h
    rcases (show #J' = 0 ∨ #J' = 1 by omega) with h | h
    · rw [card_eq_zero.1 h, union_empty]
      exact nice.down _ h3 _ (subset_insert _ _)
    · obtain ⟨y,rfl⟩ := card_eq_one.1 h
      have yT := mem_Ico.1 (singleton_subset_iff.1 hJ')
      have : X ∪ {y} = insert y X := by rw [union_comm]; rfl
      rw [this]
      by_cases e : y = p
      · rwa [e]
      · have yX : y ∉ insert p X := by
          intro h
          rcases mem_insert.1 h with h | h
          · exact e h
          · have := mem_range.1 (hX h); omega
        have := nice.right _ h3 p (mem_insert_self _ _) y yX (by omega) yT.2
        rwa [mv, erase_insert pX] at this

/-- The projection inequality. -/
theorem proj_card (nice : Nice (m+1) D) (sub : ∀ A ∈ D, A ⊆ range (m+1)) (hr : p+3 ≤ m+1)
    (size : ∀ F ∈ piv m D, #F = d) :
    #D + #(high p m D) + #((mid p m d D).image fun F => F ∩ range p) ≤
      ∑ V ∈ (Ico p (m+1)).powerset, #(proj p m d D V) + #(low p m D) := by
  classical
  set P := (range p).powerset with hP
  have e1 : ∑ V ∈ (Ico p (m+1)).powerset, #(proj p m d D V) =
      ∑ X ∈ P, #((Ico p (m+1)).powerset.filter fun V => X ∈ proj p m d D V) := by
    have h : ∀ V ∈ (Ico p (m+1)).powerset,
        #(proj p m d D V) = #(P.filter fun X => X ∈ proj p m d D V) := by
      intro V _
      congr 1
      ext X
      simp only [mem_filter, hP, mem_powerset]
      exact ⟨fun h => ⟨(mem_proj.1 h).1,h⟩,fun h => h.2⟩
    rw [sum_congr rfl h]
    simp only [card_filter]
    exact sum_comm
  have hsz : ∀ F ∈ high p m D, #(F ∩ range p) < d := by
    intro F hF
    obtain ⟨h1,h2⟩ := mem_filter.1 hF
    rw [← size F h1]
    exact card_lt_card ⟨inter_subset_left,fun h => h2 (h.trans inter_subset_right)⟩
  have e2 : #(high p m D) = ∑ X ∈ P, #((high p m D).filter fun F => F ∩ range p = X) :=
    card_eq_sum_card_fiberwise (f := fun F => F ∩ range p) (t := P) (fun A _ => by simp [hP])
  have e3 : #((mid p m d D).image fun F => F ∩ range p) =
      ∑ X ∈ P, #(((mid p m d D).image fun F => F ∩ range p).filter fun Y => Y = X) := by
    refine card_eq_sum_card_fiberwise (f := fun Y => Y) (t := P) (fun A hA => ?_)
    obtain ⟨F,_,rfl⟩ := mem_image.1 (mem_coe.1 hA)
    simp [hP]
  have e4 : #(low p m D) = ∑ X ∈ P, #((low p m D).filter fun F => F = X) := by
    refine card_eq_sum_card_fiberwise (f := fun Y => Y) (t := P) (fun A hA => ?_)
    exact mem_coe.2 (mem_powerset.2 (mem_filter.1 (mem_coe.1 hA)).2)
  rw [e1, card_by_core (p := p) sub, e2, e3, e4, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun X hX => ?_
  have hX' := mem_powerset.1 hX
  by_cases hd : d ≤ #X
  · have z1 : (high p m D).filter (fun F => F ∩ range p = X) = ∅ := by
      refine filter_eq_empty_iff.2 fun F hF h => ?_
      have := hsz F hF
      rw [h] at this
      omega
    have z2 : ((mid p m d D).image fun F => F ∩ range p).filter (fun Y => Y = X) = ∅ := by
      refine filter_eq_empty_iff.2 fun Y hY h => ?_
      obtain ⟨F,hF,rfl⟩ := mem_image.1 hY
      have := hsz F (mem_filter.1 hF).1
      have h : F ∩ range p = X := h
      rw [h] at this
      omega
    rw [z1, z2]
    simpa using large_core (mem_Ico.2 ⟨by omega,by omega⟩) hX' hd
  · exact (small_core nice sub hr size hX' (by omega)).trans (Nat.le_add_right _ _)

/-- Every core of a pivot in `mid` belongs to at most `m-p` of them. -/
lemma mid_card (sub : ∀ A ∈ D, A ⊆ range (m+1)) (size : ∀ F ∈ piv m D, #F = d) :
    #(mid p m d D) ≤ (m-p) * #((mid p m d D).image fun F => F ∩ range p) := by
  refine card_le_mul_card_image _ _ fun X hX => ?_
  rw [← Nat.card_Ico]
  have key : ∀ F ∈ (mid p m d D).filter (fun F => F ∩ range p = X),
      ∃ z ∈ Ico p m, F = insert z X := by
    intro F hF
    obtain ⟨h1,h2⟩ := mem_filter.1 hF
    obtain ⟨h3,h4,-⟩ := mem_filter.1 h1
    have h5 := (mem_filter.1 h3).1
    have h6 := mem_piv.1 h5
    have h7 := core_union (p := p) (sub F h6.1)
    have h8 := congrArg card h7
    rw [card_union_of_disjoint (disj_T inter_subset_right inter_subset_right), size F h5] at h8
    obtain ⟨z,hz⟩ := card_eq_one.1 (show #(F ∩ Ico p (m+1)) = 1 by omega)
    have zz : z ∈ F ∩ Ico p (m+1) := by rw [hz]; exact mem_singleton_self _
    rw [mem_inter, mem_Ico] at zz
    have zm : z ≠ m := fun h => h6.2.1 (h ▸ zz.1)
    refine ⟨z,mem_Ico.2 ⟨zz.2.1,by omega⟩,?_⟩
    rw [← h7, h2, hz, union_comm]; rfl
  refine le_trans (card_le_card (t := (Ico p m).image fun z => insert z X) ?_) card_image_le
  intro F hF
  obtain ⟨z,hz,rfl⟩ := key F hF
  exact mem_image_of_mem _ hz

end IncompatibleIntersections
