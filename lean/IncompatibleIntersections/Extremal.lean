module

public import IncompatibleIntersections.Uniform

/-!
# Largest admissible families

`big r s n` is the largest size of an admissible family on `range n`. We show that beyond
`N = s + r * s` points nothing is gained: a largest family that is stable under right shifts
is determined by the traces of its members on `range N`.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s m n a p d z k : ℕ} {D S M G : Fam} {A F : Finset ℕ}

open Classical in
/-- The largest size of an admissible family on `range n`. -/
noncomputable def big (r s n : ℕ) : ℕ :=
  ((range n).powerset.powerset.filter (Adm r s n)).sup card

lemma le_big (h : Adm r s n D) : #D ≤ big r s n := by
  classical
  exact le_sup (f := card) (mem_filter.2
    ⟨mem_powerset.2 fun A hA => mem_powerset.2 (h.sub A hA),h⟩)

lemma exists_big (hr : 1 ≤ r) : ∃ D, Adm r s n D ∧ #D = big r s n := by
  classical
  have : ((range n).powerset.powerset.filter (Adm r s n)).Nonempty :=
    ⟨∅,mem_filter.2 ⟨empty_mem_powerset _,by simp,fun f hf => absurd (hf ⟨0,hr⟩) (by simp)⟩⟩
  obtain ⟨D,h1,h2⟩ := exists_mem_eq_sup _ this card
  exact ⟨D,(mem_filter.1 h1).2,h2.symm⟩

/-- All subsets of members. -/
def lower (D : Fam) : Fam := D.biUnion powerset

lemma mem_lower : A ∈ lower D ↔ ∃ B ∈ D, A ⊆ B := by simp [lower]

lemma subset_lower : D ⊆ lower D := fun A hA => mem_lower.2 ⟨A,hA,subset_rfl⟩

lemma lower_down : ∀ A ∈ lower D, ∀ B ⊆ A, B ∈ lower D := by
  intro A hA B hB
  obtain ⟨C,h1,h2⟩ := mem_lower.1 hA
  exact mem_lower.2 ⟨C,h1,hB.trans h2⟩

lemma lower_adm (h : Adm r s n D) : Adm r s n (lower D) := by
  refine ⟨fun A hA => ?_,fun f hf => ?_⟩
  · obtain ⟨C,h1,h2⟩ := mem_lower.1 hA
    exact h2.trans (h.sub C h1)
  · choose g h1 h2 using fun i => mem_lower.1 (hf i)
    exact (Nat.add_le_add_right (card_le_card (biUnion_mono fun i _ => h2 i)) s).trans (h.cov g h1)

lemma exists_nice_big (hr : 1 ≤ r) : ∃ D, Nice n D ∧ Adm r s n D ∧ #D = big r s n := by
  obtain ⟨D,h1,h2⟩ := exists_big (s := s) (n := n) hr
  have h3 := lower_adm h1
  obtain ⟨E,e1,-,e3,e4,-,-⟩ := exists_nice h3.sub lower_down
  refine ⟨E,e1,e3 r s h3,le_antisymm (le_big (e3 r s h3)) ?_⟩
  rw [e4, ← h2]
  exact card_le_card subset_lower

/-! ### Families that depend on the first `a` points only -/

/-- The family of all subsets of `range n` with a trace in `G` on `range a`. -/
def infl (a n : ℕ) (G : Fam) : Fam := (range n).powerset.filter fun A => A ∩ range a ∈ G

lemma mem_infl : A ∈ infl a n G ↔ A ⊆ range n ∧ A ∩ range a ∈ G := by simp [infl]

lemma split_union (hA : A ⊆ range n) : (A ∩ range a) ∪ (A ∩ Ico a n) = A := by
  ext z
  have := fun h : z ∈ A => mem_range.1 (hA h)
  simp only [mem_union, mem_inter, mem_range, mem_Ico]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    have := this h
    by_cases e : z < a
    · exact Or.inl ⟨h,e⟩
    · exact Or.inr ⟨h,by omega,this⟩

lemma card_infl (h : a ≤ n) (hG : ∀ A ∈ G, A ⊆ range a) : #(infl a n G) = 2^(n-a) * #G := by
  have : 2^(n-a) * #G = #(G ×ˢ (Ico a n).powerset) := by
    rw [card_product, card_powerset, Nat.card_Ico, mul_comm]
  rw [this]
  refine card_bij (fun A _ => (A ∩ range a,A ∩ Ico a n)) ?_ ?_ ?_
  · intro A hA
    exact mem_product.2 ⟨(mem_infl.1 hA).2,mem_powerset.2 inter_subset_right⟩
  · intro A hA B hB e
    have e1 : A ∩ range a = B ∩ range a := congrArg Prod.fst e
    have e2 : A ∩ Ico a n = B ∩ Ico a n := congrArg Prod.snd e
    rw [← split_union (a := a) (mem_infl.1 hA).1, ← split_union (a := a) (mem_infl.1 hB).1,
      e1, e2]
  · rintro ⟨X,J⟩ hXJ
    obtain ⟨h1,h2⟩ := mem_product.1 hXJ
    have h1 : X ∈ G := h1
    have h2 : J ⊆ Ico a n := mem_powerset.1 h2
    have X1 := hG X h1
    have e1 : (X ∪ J) ∩ range a = X := by
      ext z
      have a1 := fun h => mem_range.1 (X1 h : z ∈ range a)
      have a2 := fun h => mem_Ico.1 (h2 h : z ∈ Ico a n)
      simp only [mem_inter, mem_union, mem_range]
      constructor
      · rintro ⟨h | h,h'⟩
        · exact h
        · have := a2 h; omega
      · exact fun h => ⟨Or.inl h,a1 h⟩
    have e2 : (X ∪ J) ∩ Ico a n = J := by
      ext z
      have a1 := fun h => mem_range.1 (X1 h : z ∈ range a)
      have a2 := fun h => mem_Ico.1 (h2 h : z ∈ Ico a n)
      simp only [mem_inter, mem_union, mem_Ico]
      constructor
      · rintro ⟨h | h,h'⟩
        · have := a1 h; omega
        · exact h
      · exact fun h => ⟨Or.inr h,a2 h⟩
    refine ⟨X ∪ J,mem_infl.2 ⟨union_subset (X1.trans (range_subset_range.2 h)) fun z hz =>
      mem_range.2 (mem_Ico.1 (h2 hz)).2,by rwa [e1]⟩,by rw [e1, e2]⟩

lemma infl_adm (h : a ≤ n) (hG : Adm r s a G) : Adm r s n (infl a n G) := by
  refine ⟨fun A hA => (mem_infl.1 hA).1,fun f hf => ?_⟩
  have h1 := hG.cov (fun i => f i ∩ range a) fun i => (mem_infl.1 (hf i)).2
  have h2 : univ.biUnion f ⊆ (univ.biUnion fun i => f i ∩ range a) ∪ Ico a n := by
    intro z hz
    obtain ⟨i,-,hi⟩ := mem_biUnion.1 hz
    have := mem_range.1 ((mem_infl.1 (hf i)).1 hi)
    by_cases e : z < a
    · exact mem_union_left _ (mem_biUnion.2 ⟨i,mem_univ _,mem_inter.2 ⟨hi,mem_range.2 e⟩⟩)
    · exact mem_union_right _ (mem_Ico.2 ⟨by omega,this⟩)
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h3
  omega

lemma big_infl (hr : 1 ≤ r) (h : a ≤ n) : 2^(n-a) * big r s a ≤ big r s n := by
  obtain ⟨G,h1,h2⟩ := exists_big (s := s) (n := a) hr
  rw [← h2, ← card_infl h h1.sub]
  exact le_big (infl_adm h h1)

lemma big_pos (sN : s ≤ n) : 0 < big r s n := by
  refine lt_of_lt_of_le ?_ (le_big (D := {∅}) ⟨by simp,fun f hf => ?_⟩)
  · simp
  · have : univ.biUnion f = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨i,-,hi⟩ := mem_biUnion.1 hz
      rw [mem_singleton.1 (hf i)] at hi
      simp at hi
    rw [this]; simpa using sN

/-! ### Exchanges in a largest family -/

lemma balanced_of_big (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (mx : #D = big r s (m+1)) :
    Balanced r s m D := by
  intro S M hS hM dis g
  have h1 := le_big (swap_adm nice adm hS hM dis g)
  have h2 := swap_card hS hM
  omega

/-- If an exchange gives another largest family, then each removed pivot lies in a tight tuple
without other removed pivots. -/
lemma return_tuple (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (mx : #D = big r s (m+1))
    (hS : S ⊆ piv m D) (hM : M ⊆ piv m D) (dis : Disjoint S M) (g : Guard r s m D S M)
    (le : #M ≤ #S) (hF : F ∈ M) (ne : F ≠ ∅) :
    ∃ f : Fin r → Finset ℕ, (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ ∑ i, #(f i) + s = m+1 ∧
      ∃ i, f i = F ∧ ∀ j, j ≠ i → f j ∈ piv m D ∧ f j ∉ M := by
  have ad := swap_adm nice adm hS hM dis g
  have hp := mem_piv.1 (hM hF)
  have nF : F ∉ swap m D S M := by
    intro h
    have := swap_not hS hM dis h
    rw [erase_eq_of_notMem hp.2.1] at this
    exact this hF
  have na : ¬ Adm r s (m+1) (insert F (swap m D S M)) := by
    intro h
    have h1 := le_big h
    rw [card_insert_of_notMem nF] at h1
    have h2 := swap_card hS hM
    omega
  obtain ⟨f,hf,hc⟩ : ∃ f : Fin r → Finset ℕ, (∀ i, f i ∈ insert F (swap m D S M)) ∧
      ¬ #(univ.biUnion f) + s ≤ m+1 := by
    by_contra hn
    push Not at hn
    refine na ⟨fun A hA => ?_,hn⟩
    rcases mem_insert.1 hA with rfl | h
    · exact adm.sub _ hp.1
    · exact ad.sub A h
  have c1 := card_le_erase (m := m) f
  have hD : ∀ i, (f i).erase m ∈ D := by
    intro i
    rcases mem_insert.1 (hf i) with h | h
    · rw [h, erase_eq_of_notMem hp.2.1]; exact hp.1
    · exact erase_mem_of_swap nice hS h
  obtain ⟨t1,t2,t3⟩ := tight nice adm hD (fun i => by simp) (by omega)
  obtain ⟨i,hi⟩ : ∃ i, f i = F := by
    by_contra hn
    push Not at hn
    exact hc (ad.cov f fun i => (mem_insert.1 (hf i)).resolve_left (hn i))
  have ei : (f i).erase m = F := by rw [hi, erase_eq_of_notMem hp.2.1]
  refine ⟨fun i => (f i).erase m,t2,t3,i,ei,fun j ij => ⟨t1 j,?_⟩⟩
  rcases mem_insert.1 (hf j) with h | h
  · have := t2 j i ij
    rw [ei, h, erase_eq_of_notMem hp.2.1, disjoint_self_iff_empty] at this
    exact absurd this ne
  · exact swap_not hS hM dis h

/-! ### Pivots of different sizes -/

/-- The pivots whose size satisfies `φ`. -/
def sized (m : ℕ) (D : Fam) (φ : ℕ → Prop) [DecidablePred φ] : Fam :=
  (piv m D).filter fun F => φ #F

lemma mem_sized {φ : ℕ → Prop} [DecidablePred φ] : F ∈ sized m D φ ↔ F ∈ piv m D ∧ φ #F := by
  simp [sized]

lemma swap_nice (nice : Nice (m+1) D) (sub : ∀ A ∈ D, A ⊆ range (m+1)) {φ ψ : ℕ → Prop}
    [DecidablePred φ] [DecidablePred ψ] (dis : Disjoint (sized m D φ) (sized m D ψ)) :
    Nice (m+1) (swap m D (sized m D φ) (sized m D ψ)) := by
  refine ⟨swap_down nice sub (filter_subset _ _) (filter_subset _ _) dis,?_⟩
  intro A hA x hx y hy xy ym
  rw [mem_swap] at hA ⊢
  have mvm : ∀ B, y ≠ m → mv x y (insert m B) = insert m (mv x y B) ∨ x = m := by
    intro B h
    by_cases e : x = m
    · exact Or.inr e
    · left
      ext w
      simp only [mem_mv, mem_insert]
      constructor
      · rintro (h1 | ⟨h1,h2 | h2⟩)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨h1,h2⟩)
      · rintro (h1 | h1 | h1)
        · exact Or.inr ⟨fun h => e (h.symm.trans h1),Or.inl h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1.1,Or.inr h1.2⟩
  rcases hA with ⟨h1,h2⟩ | ⟨F,hF,rfl⟩
  · have hB := nice.right A h1 x hx y hy xy ym
    refine Or.inl ⟨hB,fun hM => h2 ?_⟩
    obtain ⟨h3,h4⟩ := mem_sized.1 hM
    obtain ⟨-,h5,h6⟩ := mem_piv.1 h3
    have yM : y ≠ m := fun e => h5 (mem_mv.2 (Or.inl e.symm))
    have mA : m ∉ A := fun h => h5 (mem_mv.2 (Or.inr ⟨by omega,h⟩))
    rw [card_mv hx hy] at h4
    refine mem_sized.2 ⟨mem_piv.2 ⟨h1,mA,fun h => h6 ?_⟩,h4⟩
    rcases mvm A yM with e | e
    · rw [← e]
      exact nice.right _ h x (mem_insert_of_mem hx) y
        (fun h => (mem_insert.1 h).elim yM hy) xy ym
    · omega
  · obtain ⟨h3,h4⟩ := mem_sized.1 hF
    obtain ⟨h5,h6,-⟩ := mem_piv.1 h3
    have yM : y ≠ m := fun e => hy (e ▸ mem_insert_self _ _)
    have xM : x ≠ m := by omega
    have xF : x ∈ F := (mem_insert.1 hx).resolve_left xM
    have yF : y ∉ F := fun h => hy (mem_insert_of_mem h)
    have e := (mvm F yM).resolve_right xM
    rw [e]
    by_cases hp : insert m (mv x y F) ∈ D
    · refine Or.inl ⟨hp,fun h => ?_⟩
      exact (mem_piv.1 (mem_sized.1 h).1).2.1 (mem_insert_self _ _)
    · refine Or.inr ⟨mv x y F,mem_sized.2 ⟨mem_piv.2 ⟨nice.right F h5 x xF y yF xy ym,?_,hp⟩,?_⟩,rfl⟩
      · intro h
        rcases mem_mv.1 h with h | h
        · exact yM h.symm
        · exact h6 h.2
      · rwa [card_mv xF yF]

/-- The pivots that remain after an exchange. -/
lemma piv_swap (hS : S ⊆ piv m D) (hM : M ⊆ piv m D) :
    piv m (swap m D S M) = piv m D \ (S ∪ M) := by
  ext A
  simp only [mem_piv, mem_sdiff, mem_union, mem_swap]
  constructor
  · rintro ⟨h | ⟨F,hF,rfl⟩,h1,h2⟩
    · push Not at h2
      refine ⟨⟨h.1,h1,fun h' => ?_⟩,?_⟩
      · exact absurd (mem_insert_self _ _) (mem_piv.1 (hM (h2.1 h'))).2.1
      · rintro (h' | h')
        · exact h2.2 A h' rfl
        · exact h.2 h'
    · exact absurd (mem_insert_self _ _) h1
  · rintro ⟨⟨h1,h2,h3⟩,h4⟩
    push Not at h4
    refine ⟨Or.inl ⟨h1,h4.2⟩,h2,?_⟩
    rintro (h | ⟨F,hF,e⟩)
    · exact h3 h.1
    · have hF' := (mem_piv.1 (hS hF)).2.1
      have : F = A := by rw [← erase_insert hF', e, erase_insert h2]
      exact h4.1 (this ▸ hF)

lemma average {f : Fin r → Finset ℕ} (h : ∑ i, #(f i) + s = m+1) :
    ∑ j, (r*#(f j)+s) = ∑ _j : Fin r, (m+1) := by
  have e1 : ∑ j, (r*#(f j)+s) = r * (∑ j, #(f j) + s) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_add]
  have e2 : ∑ _j : Fin r, (m+1) = r * (m+1) := by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [e1, e2, h]

lemma sized_guard_lt (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) :
    Guard r s m D (sized m D fun c => m+1 < r*c+s) (sized m D fun c => r*c+s < m+1) := by
  rintro f hf hm hc ⟨i,hi⟩
  obtain ⟨t1,-,t3⟩ := tight nice adm hf hm hc
  by_contra hn
  push Not at hn
  have h1 : ∀ j, m+1 ≤ r*#(f j)+s := by
    intro j
    by_contra h
    exact hn j (mem_sized.2 ⟨t1 j,by omega⟩)
  have h2 : ∑ _j : Fin r, (m+1) < ∑ j, (r*#(f j)+s) :=
    sum_lt_sum (fun j _ => h1 j) ⟨i,mem_univ _,(mem_sized.1 hi).2⟩
  rw [average t3] at h2
  exact lt_irrefl _ h2

lemma sized_guard_gt (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) :
    Guard r s m D (sized m D fun c => r*c+s < m+1) (sized m D fun c => m+1 < r*c+s) := by
  rintro f hf hm hc ⟨i,hi⟩
  obtain ⟨t1,-,t3⟩ := tight nice adm hf hm hc
  by_contra hn
  push Not at hn
  have h1 : ∀ j, r*#(f j)+s ≤ m+1 := by
    intro j
    by_contra h
    exact hn j (mem_sized.2 ⟨t1 j,by omega⟩)
  have h2 : ∑ j, (r*#(f j)+s) < ∑ _j : Fin r, (m+1) :=
    sum_lt_sum (fun j _ => h1 j) ⟨i,mem_univ _,(mem_sized.1 hi).2⟩
  rw [average t3] at h2
  exact lt_irrefl _ h2

lemma sized_disj : Disjoint (sized m D fun c => r*c+s < m+1) (sized m D fun c => m+1 < r*c+s) := by
  rw [disjoint_left]
  intro F h1 h2
  have := (mem_sized.1 h1).2
  have := (mem_sized.1 h2).2
  omega

lemma two_others (hr : 3 ≤ r) (i : Fin r) : ∃ j k : Fin r, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  have h : 1 < #(univ.erase i) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.1 h
  exact ⟨j,k,(mem_erase.1 hj).1,(mem_erase.1 hk).1,jk⟩

/-- A trace `P` outside a largest family `G` leaves too few points uncovered together with suitable
members of `G`. There are at least two positions for these members. -/
lemma completion {N : ℕ} {P : Finset ℕ} (hr : 3 ≤ r) (sN : s ≤ N) (hG : Adm r s N G)
    (mx : #G = big r s N) (hP : P ⊆ range N) (hPG : P ∉ G) :
    ∃ (i j k : Fin r) (h : Fin r → Finset ℕ), j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ h i = P ∧
      (∀ l, l ≠ i → h l ∈ G) ∧ N < #(univ.biUnion h) + s := by
  obtain ⟨g₀,hg₀⟩ : G.Nonempty := by
    rw [← card_pos, mx]
    exact big_pos sN
  obtain ⟨f,hf,hc⟩ : ∃ f : Fin r → Finset ℕ, (∀ i, f i ∈ insert P G) ∧
      ¬ #(univ.biUnion f) + s ≤ N := by
    by_contra hn
    push Not at hn
    have h1 : Adm r s N (insert P G) := by
      refine ⟨fun B hB => ?_,hn⟩
      rcases mem_insert.1 hB with rfl | h
      · exact hP
      · exact hG.sub B h
    have h2 := le_big h1
    rw [card_insert_of_notMem hPG] at h2
    omega
  obtain ⟨i,hi⟩ : ∃ i, f i = P := by
    by_contra hn
    push Not at hn
    exact hc (hG.cov f fun i => (mem_insert.1 (hf i)).resolve_left (hn i))
  obtain ⟨j,k,ji,ki,jk⟩ := two_others hr i
  classical
  let h : Fin r → Finset ℕ := fun l => if l = i then P else if f l ∈ G then f l else g₀
  have h1 : h i = P := by simp [h]
  refine ⟨i,j,k,h,ji,ki,jk,h1,fun l hl => ?_,?_⟩
  · by_cases hl' : f l ∈ G <;> simp [h, hl, hl', hg₀]
  · have sub : univ.biUnion f ⊆ univ.biUnion h := by
      refine biUnion_subset.2 fun l _ => ?_
      rcases mem_insert.1 (hf l) with e | e
      · rw [e, ← h1]; exact subset_biUnion_of_mem h (mem_univ i)
      · by_cases hl : l = i
        · rw [hl, hi, ← h1]; exact subset_biUnion_of_mem h (mem_univ i)
        · have : h l = f l := by simp [h, hl, e]
          rw [← this]; exact subset_biUnion_of_mem h (mem_univ l)
    have := card_le_card sub
    omega

/-- A largest family whose pivots all have the same size has no pivots. -/
lemma no_uniform (hr : 3 ≤ r) (hs : 1 ≤ s) (nice : Nice (m+1) D) (adm : Adm r s (m+1) D)
    (mx : #D = big r s (m+1)) (hm : s+r*s < m+1) (size : ∀ F ∈ piv m D, r*#F+s = m+1) :
    piv m D = ∅ := by
  by_contra ne
  obtain ⟨F₀,h₀⟩ := ne_empty_iff_nonempty.1 ne
  obtain ⟨d,hd⟩ : ∃ d, #F₀ = d := ⟨_,rfl⟩
  have e₀ := size F₀ h₀
  rw [hd] at e₀
  have ds : s < d := by
    by_contra h
    have := Nat.mul_le_mul_left r (show d ≤ s by omega)
    omega
  have rd : r ≤ r*d := Nat.le_mul_of_pos_right r (by omega)
  have size' : ∀ F ∈ piv m D, #F = d := by
    intro F hF
    have := size F hF
    exact Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (by omega)
  obtain ⟨p,hp⟩ : ∃ p, p + r = m+1 := ⟨m+1-r,by omega⟩
  have bal := balanced_of_big nice adm mx
  have small : ∑ V ∈ (Ico p (m+1)).powerset, #(proj p m d D V) ≤ #D := by
    calc _ ≤ ∑ _V ∈ (Ico p (m+1)).powerset, big r s p :=
          sum_le_sum fun V hV => le_big (proj_adm nice adm e₀ hp (by omega) (mem_powerset.1 hV))
      _ = 2^(m+1-p) * big r s p := by
          rw [sum_const, card_powerset, Nat.card_Ico, smul_eq_mul]
      _ ≤ #D := by rw [mx]; exact big_infl (by omega) (by omega)
  obtain ⟨u1,u2⟩ := uniform nice adm hr e₀ hp (by omega) (by omega) size' bal small
  have pT : p ∈ Ico p m := mem_Ico.2 ⟨le_rfl,by omega⟩
  have u3 := u2 p pT
  have all : ∀ W ∈ high p m D, p ∈ W := by
    have h1 : (high p m D).filter (fun W => p ∈ W) = high p m D :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro W hW
    rw [← h1] at hW
    exact (mem_filter.1 hW).2
  have u4 : #((high p m D).filter fun W => p ∈ W) ≤ #(high p m D) :=
    card_le_card (filter_subset _ _)
  have lowp : low p m D ⊆ piv m D := filter_subset _ _
  have highp : high p m D ⊆ piv m D := filter_subset _ _
  have dis : Disjoint (high p m D) (low p m D) := by
    rw [disjoint_left]
    intro F h1 h2
    exact (mem_filter.1 h1).2 (mem_filter.1 h2).2
  have or' : ∀ F ∈ piv m D, F ∉ low p m D → F ∈ high p m D := fun F hF h =>
    mem_filter.2 ⟨hF,fun h' => h (mem_filter.2 ⟨hF,h'⟩)⟩
  have g : Guard r s m D (high p m D) (low p m D) := by
    rintro f hf hm hc ⟨i,hi⟩
    obtain ⟨t1,t2,-⟩ := tight nice adm hf hm hc
    obtain ⟨j,-,ji,-,-⟩ := two_others hr i
    refine ⟨j,?_⟩
    by_contra h
    exact disjoint_left.1 (t2 j i ji) (all _ (or' _ (t1 j) h)) (all _ hi)
  have pos : 0 < #(low p m D) := by
    have := low_add_high (p := p) (m := m) (D := D)
    have := card_pos.2 ⟨F₀,h₀⟩
    omega
  obtain ⟨F,hF⟩ := card_pos.1 pos
  have Fne : F ≠ ∅ := by
    rintro rfl
    have := size' _ (lowp hF)
    simp at this
    omega
  obtain ⟨f,t2,-,i,-,h⟩ := return_tuple nice adm mx highp lowp dis g (by omega) hF Fne
  obtain ⟨j,k,ji,ki,jk⟩ := two_others hr i
  exact disjoint_left.1 (t2 j k jk) (all _ (or' _ (h j ji).1 (h j ji).2))
    (all _ (or' _ (h k ki).1 (h k ki).2))

/-- A largest family that is stable under right shifts does not depend on its last point. -/
theorem no_pivots (hr : 3 ≤ r) (hs : 1 ≤ s) (nice : Nice (m+1) D) (adm : Adm r s (m+1) D)
    (mx : #D = big r s (m+1)) (hm : s+r*s < m+1) : piv m D = ∅ := by
  set L := sized m D fun c => r*c+s < m+1 with hL
  set U := sized m D fun c => m+1 < r*c+s with hU
  have Lp : L ⊆ piv m D := filter_subset _ _
  have Up : U ⊆ piv m D := filter_subset _ _
  have dis : Disjoint L U := sized_disj
  have g1 : Guard r s m D U L := sized_guard_lt nice adm
  have g2 : Guard r s m D L U := sized_guard_gt nice adm
  have bal := balanced_of_big nice adm mx
  have c1 := bal U L Up Lp dis.symm g1
  have c2 := bal L U Lp Up dis g2
  -- no pivots of average size
  have rest : piv m D ⊆ L ∪ U := by
    have nice' : Nice (m+1) (swap m D L U) := swap_nice nice adm.sub dis
    have adm' := swap_adm nice adm Lp Up dis g2
    have mx' : #(swap m D L U) = big r s (m+1) := by
      have := swap_card (D := D) Lp Up
      omega
    have h := no_uniform hr hs nice' adm' mx' hm (by
      intro F hF
      rw [piv_swap Lp Up, mem_sdiff, mem_union] at hF
      push Not at hF
      have h1 : ¬ (r*#F+s < m+1) := fun h => hF.2.1 (mem_sized.2 ⟨hF.1,h⟩)
      have h2 : ¬ (m+1 < r*#F+s) := fun h => hF.2.2 (mem_sized.2 ⟨hF.1,h⟩)
      omega)
    rw [piv_swap Lp Up] at h
    exact sdiff_eq_empty_iff_subset.1 h
  by_contra ne
  have Une : U.Nonempty := by
    obtain ⟨F₀,h₀⟩ := ne_empty_iff_nonempty.1 ne
    rcases mem_union.1 (rest h₀) with h | h
    · exact card_pos.1 (by have := card_pos.2 ⟨F₀,h⟩; omega)
    · exact ⟨F₀,h⟩
  have Lne : L.Nonempty := card_pos.1 (by have := card_pos.2 Une; omega)
  obtain ⟨A,hA,mA⟩ := exists_min_image U card Une
  obtain ⟨B,hB,mB⟩ := exists_max_image L card Lne
  have a1 := (mem_sized.1 hA).2
  have b1 := (mem_sized.1 hB).2
  have AB : #B < #A := by
    by_contra h
    have := Nat.mul_le_mul_left r (show #A ≤ #B by omega)
    omega
  have Ane : A ≠ ∅ := by rintro rfl; simp at AB
  have Bne : B ≠ ∅ := by
    rintro rfl
    have hp := mem_piv.1 (Up hA)
    exact Ane (piv_max nice adm.sub (Lp hB) hp.1 hp.2.1 (empty_subset _)).symm
  obtain ⟨f,-,f1,i,f2,f3⟩ := return_tuple nice adm mx Lp Up dis g2 (by omega) hA Ane
  obtain ⟨h,-,h1,j,h2,h3⟩ := return_tuple nice adm mx Up Lp dis.symm g1 (by omega) hB Bne
  have f4 : ∑ l ∈ univ.erase i, #(f l) ≤ (r-1) * #B := by
    calc _ ≤ ∑ _l ∈ univ.erase i, #B := sum_le_sum fun l hl => by
          have := f3 l (mem_erase.1 hl).1
          exact mB _ ((mem_union.1 (rest this.1)).resolve_right this.2)
      _ = _ := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  have h4 : (r-1) * #A ≤ ∑ l ∈ univ.erase j, #(h l) := by
    calc _ = ∑ _l ∈ univ.erase j, #A := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun l hl => by
          have := h3 l (mem_erase.1 hl).1
          exact mA _ ((mem_union.1 (rest this.1)).resolve_left this.2)
  rw [← add_sum_erase _ _ (mem_univ i), f2] at f1
  rw [← add_sum_erase _ _ (mem_univ j), h2] at h1
  obtain ⟨c,rfl⟩ : ∃ c, r = c+2 := ⟨r-2,by omega⟩
  have e : c+2-1 = c+1 := by omega
  rw [e] at f4 h4
  have := Nat.mul_le_mul_left c AB
  nlinarith

/-! ### Families without pivots -/

/-- The members without the point `m`. -/
def cut (m : ℕ) (D : Fam) : Fam := D.filter fun A => m ∉ A

lemma cut_spec (hr : 1 ≤ r) (nice : Nice (m+1) D) (adm : Adm r s (m+1) D) (h0 : piv m D = ∅) :
    Nice m (cut m D) ∧ Adm r s m (cut m D) ∧ #D = 2 * #(cut m D) ∧
      ∀ A ∈ D, A.erase m ∈ cut m D := by
  have up : ∀ A ∈ cut m D, insert m A ∈ D := by
    intro A hA
    obtain ⟨h1,h2⟩ := mem_filter.1 hA
    by_contra h
    have : A ∈ piv m D := mem_piv.2 ⟨h1,h2,h⟩
    simp [h0] at this
  have er : ∀ A ∈ D, A.erase m ∈ cut m D := fun A hA =>
    mem_filter.2 ⟨nice.down A hA _ (erase_subset _ _),by simp⟩
  refine ⟨⟨fun A hA B hB => ?_,fun A hA x hx y hy xy ym => ?_⟩,⟨fun A hA z hz => ?_,fun f hf => ?_⟩,
    ?_,er⟩
  · obtain ⟨h1,h2⟩ := mem_filter.1 hA
    exact mem_filter.2 ⟨nice.down A h1 B hB,fun h => h2 (hB h)⟩
  · obtain ⟨h1,h2⟩ := mem_filter.1 hA
    refine mem_filter.2 ⟨nice.right A h1 x hx y hy xy (by omega),fun h => ?_⟩
    rcases mem_mv.1 h with h | h
    · omega
    · exact h2 h.2
  · obtain ⟨h1,h2⟩ := mem_filter.1 hA
    have := mem_range.1 (adm.sub A h1 hz)
    have : z ≠ m := fun e => h2 (e ▸ hz)
    exact mem_range.2 (by omega)
  · have h1 := adm.cov (fun i => insert m (f i)) fun i => up _ (hf i)
    have h2 : insert m (univ.biUnion f) ⊆ univ.biUnion fun i => insert m (f i) := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_biUnion.2 ⟨⟨0,hr⟩,mem_univ _,mem_insert_self _ _⟩
      · obtain ⟨i,-,hi⟩ := mem_biUnion.1 hz
        exact mem_biUnion.2 ⟨i,mem_univ _,mem_insert_of_mem hi⟩
    have h3 := card_le_card h2
    rw [card_insert_of_notMem] at h3
    · omega
    · intro h
      obtain ⟨i,-,hi⟩ := mem_biUnion.1 h
      exact (mem_filter.1 (hf i)).2 hi
  · have h1 := card_filter_add_card_filter_not (s := D) (fun A => m ∉ A)
    have h2 : #(D.filter fun A => ¬ m ∉ A) = #(cut m D) := by
      refine card_bij (fun A _ => A.erase m) (fun A hA => er A (mem_filter.1 hA).1) ?_ ?_
      · intro A hA B hB e
        have a := not_not.1 (mem_filter.1 hA).2
        have b := not_not.1 (mem_filter.1 hB).2
        have e : A.erase m = B.erase m := e
        rw [← insert_erase a, ← insert_erase b, e]
      · intro A hA
        exact ⟨insert m A,mem_filter.2 ⟨up A hA,by simp⟩,erase_insert (mem_filter.1 hA).2⟩
    rw [h2] at h1
    have : #(cut m D) = #(D.filter fun A => m ∉ A) := rfl
    omega

/-- `N = s + r * s`. A largest stable family on more points comes from one on `range N`. -/
theorem from_core (hr : 3 ≤ r) (hs : 1 ≤ s) (n : ℕ) (hn : s+r*s ≤ n) :
    big r s n = 2^(n-(s+r*s)) * big r s (s+r*s) ∧
      ∀ D, Nice n D → Adm r s n D → #D = big r s n →
        ∃ G, Adm r s (s+r*s) G ∧ #G = big r s (s+r*s) ∧ ∀ A ∈ D, A ∩ range (s+r*s) ∈ G := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨by simp,fun D _ adm mx => ⟨D,adm,mx,fun A hA => ?_⟩⟩
    rwa [inter_eq_left.2 (adm.sub A hA)]
  | succ n hn ih =>
    obtain ⟨ih1,ih2⟩ := ih
    have step : ∀ D, Nice (n+1) D → Adm r s (n+1) D → #D = big r s (n+1) →
        Nice n (cut n D) ∧ Adm r s n (cut n D) ∧ #D = 2 * #(cut n D) ∧
          (∀ A ∈ D, A.erase n ∈ cut n D) ∧ #(cut n D) = big r s n := by
      intro D nice adm mx
      obtain ⟨c1,c2,c3,c4⟩ :=
        cut_spec (by omega) nice adm (no_pivots hr hs nice adm mx (by omega))
      have h1 := le_big c2
      have h2 := big_infl (r := r) (s := s) (by omega) (show n ≤ n+1 by omega)
      have e : n+1-n = 1 := by omega
      rw [e, pow_one] at h2
      exact ⟨c1,c2,c3,c4,by omega⟩
    constructor
    · obtain ⟨D,d1,d2,d3⟩ := exists_nice_big (r := r) (s := s) (n := n+1) (by omega)
      obtain ⟨-,-,c3,-,c5⟩ := step D d1 d2 d3
      rw [← d3, c3, c5, ih1, show n+1-(s+r*s) = n-(s+r*s)+1 by omega, pow_succ]
      ring
    · intro D nice adm mx
      obtain ⟨c1,c2,-,c4,c5⟩ := step D nice adm mx
      obtain ⟨G,g1,g2,g3⟩ := ih2 _ c1 c2 c5
      refine ⟨G,g1,g2,fun A hA => ?_⟩
      have := g3 _ (c4 A hA)
      rwa [erase_inter, erase_eq_of_notMem] at this
      intro h
      have := mem_range.1 (mem_inter.1 h).2
      omega

end IncompatibleIntersections
