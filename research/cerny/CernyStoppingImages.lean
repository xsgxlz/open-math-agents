import FormalConjecturesForMathlib.Computability.DFA
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Option

namespace CernyProgress.TwoSidedCuts

open scoped Classical
variable {α σ τ : Type*}

/-- Only intermediate vertices reached from an initial state and still
able to finish need to be counted. Intermediate initial states are free. -/
theorem short_productive_path [DecidableEq τ] (D : DFA α τ) (A B : Finset τ)
    (goal : τ→Prop) (can : ∃ x∈A, ∃ w, goal (D.evalFrom x w))
    (keep : ∀ x∈A, ∀ u v, ¬goal (D.evalFrom x u) → goal (D.evalFrom x (u++v)) →
      D.evalFrom x u∈B) :
    ∃ x∈A, ∃ w, goal (D.evalFrom x w) ∧ w.length≤(B\A).card+1 := by
  classical
  let P (k : ℕ) := ∃ x∈A, ∃ w : List α, goal (D.evalFrom x w) ∧ w.length=k
  obtain ⟨x₀,h₀,w₀,d₀⟩ := can
  have ex : ∃ k,P k := ⟨_,x₀,h₀,w₀,d₀,rfl⟩
  obtain ⟨x,hx,w,done,len⟩ := Nat.find_spec ex
  have least (y : τ) (hy : y∈A) (v : List α) (d : goal (D.evalFrom y v)) : w.length≤v.length :=
    len.trans_le (Nat.find_min' ex ⟨y,hy,v,d,rfl⟩)
  let st (i : ℕ) := D.evalFrom x (w.take i)
  have suffix (i : ℕ) : goal (D.evalFrom (st i) (w.drop i)) := by
    change goal (D.evalFrom (D.evalFrom x (w.take i)) _)
    rwa [←DFA.evalFrom_of_append,List.take_append_drop]
  have inside (i : ℕ) (hi : i+1<w.length) : st (i+1)∈B\A := by
    apply Finset.mem_sdiff.mpr
    constructor
    · apply keep x hx (w.take (i+1)) (w.drop (i+1))
      · intro h
        have c := least x hx _ h
        simp only [List.length_take] at c
        omega
      · simpa only [List.take_append_drop] using done
    · intro bad
      have c := least _ bad _ (suffix (i+1))
      simp only [List.length_drop] at c
      omega
  have distinct (i j : ℕ) (lt : i<j) (small : j<w.length) (eq : st i=st j) : False := by
    have ok : goal (D.evalFrom x (w.take i++w.drop j)) := by
      rw [DFA.evalFrom_of_append]; change goal (D.evalFrom (st i) _)
      rw [eq]; exact suffix j
    have c := least x hx _ ok
    simp only [List.length_append,List.length_take,List.length_drop] at c
    omega
  have count := Finset.card_le_card_of_injOn (s:=Finset.range (w.length-1)) (t:=B\A)
    (fun i => st (i+1)) (fun i hi => inside i (by have := Finset.mem_range.mp hi; omega)) (by
      intro i hi j hj eq
      have ii := Finset.mem_range.mp hi; have jj := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with h|h|h
      · exact (distinct _ _ (by omega : i+1<j+1) (by omega) eq).elim
      · exact h
      · exact (distinct _ _ (by omega : j+1<i+1) (by omega) eq.symm).elim)
  rw [Finset.card_range] at count
  exact ⟨x,hx,w,done,by omega⟩

variable [Fintype σ] [DecidableEq σ]

def pre (M : DFA α σ) (a : α) (S : Finset σ) := Finset.univ.filter (fun x => M.step x a∈S)

def backward (M : DFA α σ) : DFA α (Finset σ) where
  start := ∅
  accept := ∅
  step S a := pre M a S

private theorem reads (M : DFA α σ) (S : Finset σ) (w : List α) (x : σ) :
    x∈(backward M).evalFrom S w ↔ M.evalFrom x w.reverse∈S := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons,ih,List.reverse_cons,DFA.evalFrom_of_append]
    simp [backward,pre,DFA.evalFrom]

def Cheap (M : DFA α σ) (s : ℕ) (T : Finset σ) : Prop :=
  ∃ w : List α, w.length≤s ∧ ∃ z, ∀ q∈T, M.evalFrom q w=z

/-- A cheap suffix for any seed shore can follow a prefix whose length is
bounded by the number of nonseed proper shores plus one. -/
theorem reset_from_shores (M : DFA α σ) (A B : Finset (Finset σ)) (s : ℕ)
    (initial : A⊆B) (cheap : ∀ T∈A, Cheap M s T)
    (closed : ∀ S∈B, ∀ a, (pre M a S).Nonempty → pre M a S≠Finset.univ → pre M a S∈B)
    (can : ∃ T∈A, ∃ p : List α, ∀ x, M.evalFrom x p∈T) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length≤s+(B\A).card+1 := by
  classical
  let D := backward M
  have all_or_none (T : Finset σ) (v : List α) (flag : T=∅ ∨ T=Finset.univ) :
      D.evalFrom T v=T := by
    rcases flag with rfl|rfl <;> ext x <;> simp [D,reads]
  have invariant (T : Finset σ) (hT : T∈B) (u : List α) :
      D.evalFrom T u∈B ∨ D.evalFrom T u=∅ ∨ D.evalFrom T u=Finset.univ := by
    induction u generalizing T with
    | nil => exact Or.inl hT
    | cons a u ih =>
      rw [DFA.evalFrom_cons]
      change D.evalFrom (pre M a T) u∈B ∨ _
      by_cases zero : pre M a T=∅
      · exact Or.inr (Or.inl ((all_or_none _ u (Or.inl zero)).trans zero))
      by_cases full : pre M a T=Finset.univ
      · exact Or.inr (Or.inr ((all_or_none _ u (Or.inr full)).trans full))
      exact ih _ (closed T hT a (Finset.nonempty_iff_ne_empty.mpr zero) full)
  obtain ⟨T,hT,p,hp⟩ := can
  have target : D.evalFrom T p.reverse=Finset.univ := by
    ext x; simp [D,reads,hp x]
  obtain ⟨U,hU,v,hit,len⟩ := short_productive_path D A B (·=Finset.univ)
    ⟨T,hT,p.reverse,target⟩ (by
      intro S hS u v no done
      rcases invariant S (initial hS) u with yes|empty|full
      · exact yes
      · rw [DFA.evalFrom_of_append,all_or_none _ v (Or.inl empty)] at done
        exact False.elim (no done)
      · exact False.elim (no full))
  obtain ⟨z,zl,q,hq⟩ := cheap U hU
  refine ⟨v.reverse++z,⟨q,fun x => ?_⟩,?_⟩
  · rw [DFA.evalFrom_of_append]
    apply hq
    apply (reads M U v x).mp
    change x∈D.evalFrom U v; rw [hit]; exact Finset.mem_univ _
  · simp only [List.length_append,List.length_reverse]; omega

def observe (C : τ→Finset σ) (t : Option τ) (x y : σ) : Prop :=
  match t with | none => True | some j => (x∈C j ↔ y∈C j)

/-- Pulling back an unoriented cut either gives another cut or makes
the test constant. Opposite orientations are identified. -/
def dual (next : τ→α→Option τ) : DFA α (Option τ) where
  start := none
  accept := ∅
  step p a := p.bind (fun t => next t a)

omit [Fintype σ] [DecidableEq σ] in
private theorem read_dual (M : DFA α σ) (C : τ→Finset σ) (next : τ→α→Option τ)
    (pull : ∀ t a x y, observe C (next t a) x y ↔ (M.step x a∈C t ↔ M.step y a∈C t))
    (t : Option τ) (w : List α) (x y : σ) :
    observe C ((dual next).evalFrom t w) x y ↔
      observe C t (M.evalFrom x w.reverse) (M.evalFrom y w.reverse) := by
  induction w generalizing t with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons,ih,List.reverse_cons,DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    cases t with
    | none => rfl
    | some t => exact pull t a _ _

/-- Every seed has short (possibly different) reset words for both
shores. A bridge to a constant test then costs at most the number of
unseeded unoriented cuts plus one. -/
theorem reset_from_both_shores [Fintype τ] [DecidableEq τ] (M : DFA α σ)
    (sync : M.IsSynchronizing) (C : τ→Finset σ) (next : τ→α→Option τ)
    (proper : ∀ t, ∃ x∈C t, ∃ y, y∉C t)
    (pull : ∀ t a x y, observe C (next t a) x y ↔ (M.step x a∈C t ↔ M.step y a∈C t))
    (A : Finset τ) (live : A.Nonempty) (s : ℕ)
    (cheap : ∀ t∈A, Cheap M s (C t) ∧ Cheap M s (Finset.univ\C t)) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length≤s+(Fintype.card τ-A.card)+1 := by
  classical
  let D := dual next
  let insertCut : τ ↪ Option τ := ⟨some,Option.some_injective _⟩
  let starts := A.map insertCut
  let family := (Finset.univ : Finset τ).map insertCut
  obtain ⟨p,z,hp⟩ := sync
  obtain ⟨t,ht⟩ := live
  have killed : D.evalFrom (some t) p.reverse=none := by
    cases eq : D.evalFrom (some t) p.reverse with
    | none => rfl
    | some j =>
      obtain ⟨x,hx,y,hy⟩ := proper j
      have h := (read_dual M C next pull (some t) p.reverse x y).mpr
        (by simp only [List.reverse_reverse,hp]; rfl)
      change observe C (D.evalFrom (some t) p.reverse) x y at h
      rw [eq] at h
      exact False.elim (hy (h.mp hx))
  have mem (j : τ) (hj : j∈A) : some j∈starts := Finset.mem_map.mpr ⟨j,hj,rfl⟩
  obtain ⟨q,hq,w,done,len⟩ := short_productive_path D starts family (·=none)
    ⟨some t,mem t ht,p.reverse,killed⟩ (by
      intro S _ u _ no _
      cases eq : D.evalFrom S u with
      | none => exact False.elim (no eq)
      | some j => exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
  have within (x y : σ) : M.evalFrom x w.reverse∈C j ↔ M.evalFrom y w.reverse∈C j := by
    apply (read_dual M C next pull (some j) w x y).mp
    change observe C (D.evalFrom (insertCut j) w) x y
    rw [done]; trivial
  have counts : (family\starts).card=Fintype.card τ-A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.map_subset_map.mpr (Finset.subset_univ A))]
    simp
  have finish : ∃ v : List α, v.length≤s ∧ ∃ r, ∀ x, M.evalFrom (M.evalFrom x w.reverse) v=r := by
    by_cases side : M.evalFrom M.start w.reverse∈C j
    · obtain ⟨v,vl,r,hr⟩ := (cheap j hj).1
      exact ⟨v,vl,r,fun x => hr _ ((within M.start x).mp side)⟩
    · obtain ⟨v,vl,r,hr⟩ := (cheap j hj).2
      exact ⟨v,vl,r,fun x => hr _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun h => side ((within x M.start).mp h)⟩)⟩
  obtain ⟨v,vl,r,hr⟩ := finish
  refine ⟨w.reverse++v,⟨r,fun x => by rw [DFA.evalFrom_of_append]; exact hr x⟩,?_⟩
  rw [counts] at len
  simp only [List.length_append,List.length_reverse]; omega

/-- A family is laminar when two of its members are nested or disjoint. -/
def Laminar (L : Finset (Finset σ)) : Prop :=
  ∀ S∈L, ∀ T∈L, S⊆T ∨ T⊆S ∨ Disjoint S T

omit [Fintype σ] in
/-- A laminar family of sets of size at least two in a nonempty
universe of size n has at most n-1 members. -/
theorem laminar_internal_count (U : Finset σ) (L : Finset (Finset σ))
    (live : U.Nonempty) (inside : ∀ T∈L, T⊆U) (size : ∀ T∈L, 1<T.card)
    (lam : Laminar L) : L.card+1≤U.card := by
  classical
  generalize h : U.card = n
  induction n using Nat.strong_induction_on generalizing U L with
  | h n ih =>
    by_cases nonempty : L.Nonempty
    · obtain ⟨S,hS,minimal⟩ := Finset.exists_min_image L Finset.card nonempty
      obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (size S hS)
      have xU := inside S hS hx
      have yU := inside S hS hy
      have block (T : Finset σ) (hT : T∈L) (inter : ∃ z, z∈S ∧ z∈T) : S⊆T := by
        rcases lam S hS T hT with sub|sub|dis
        · exact sub
        · exact (Finset.eq_of_subset_of_card_le sub (minimal T hT)).ge
        · obtain ⟨z,zS,zT⟩ := inter
          exact (Finset.disjoint_left.mp dis zS zT).elim
      let remaining := L.erase S
      let f (T : Finset σ) := T.erase x
      have inj : Set.InjOn f (remaining : Set (Finset σ)) := by
        intro T hT R hR eq
        have t := (Finset.mem_erase.mp hT).2
        have r := (Finset.mem_erase.mp hR).2
        have others (z : σ) (zx : z≠x) : z∈T ↔ z∈R := by
          have same : z∈f T ↔ z∈f R := by rw [eq]
          simpa [f,zx] using same
        ext z
        by_cases zx : z=x
        · subst z
          exact ⟨fun xt => block R r ⟨y,hy,(others y xy.symm).mp (block T t ⟨x,hx,xt⟩ hy)⟩ hx,
            fun xr => block T t ⟨y,hy,(others y xy.symm).mpr (block R r ⟨x,hx,xr⟩ hy)⟩ hx⟩
        · exact others _ zx
      have newSize (T : Finset σ) (hT : T∈remaining) : 1<(f T).card := by
        obtain ⟨ne,t⟩ := Finset.mem_erase.mp hT
        by_cases xt : x∈T
        · have sub := block T t ⟨x,hx,xt⟩
          have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne.symm⟩)
          have ss := size S hS
          simp only [f,Finset.card_erase_of_mem xt]
          omega
        · simpa [f,Finset.erase_eq_of_notMem xt] using size T t
      have erased := Finset.card_erase_of_mem xU
      have pos := Finset.card_pos.mpr live
      have smaller := ih (U.erase x).card (by omega) (U.erase x) (remaining.image f)
        ⟨y,Finset.mem_erase.mpr ⟨xy.symm,yU⟩⟩ (by
          intro T hT
          obtain ⟨R,r,rfl⟩ := Finset.mem_image.mp hT
          exact Finset.erase_subset_erase x (inside R (Finset.mem_erase.mp r).2)) (by
          intro T hT
          obtain ⟨R,r,rfl⟩ := Finset.mem_image.mp hT
          exact newSize R r) (by
          intro T hT R hR
          obtain ⟨V,v,rfl⟩ := Finset.mem_image.mp hT
          obtain ⟨W,w,rfl⟩ := Finset.mem_image.mp hR
          rcases lam V (Finset.mem_erase.mp v).2 W (Finset.mem_erase.mp w).2 with le|le|dis
          · exact Or.inl (Finset.erase_subset_erase x le)
          · exact Or.inr (Or.inl (Finset.erase_subset_erase x le))
          · exact Or.inr (Or.inr (dis.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)))) rfl
      rw [Finset.card_image_of_injOn inj,show remaining.card = L.card-1 from Finset.card_erase_of_mem hS] at smaller
      omega
    · have emp := Finset.not_nonempty_iff_eq_empty.mp nonempty
      have pos := Finset.card_pos.mpr live
      simp [emp]; omega

def shores (L : Finset (Finset σ)) := L ∪ L.image (fun T => Tᶜ)

omit [Fintype σ] [DecidableEq σ] in
/-- Among the minimal members of a nonempty separating laminar family
of nonempty sets, every member is a singleton. -/
theorem laminar_has_singleton (L : Finset (Finset σ)) (live : L.Nonempty)
    (proper : ∀ T∈L, T.Nonempty) (lam : Laminar L)
    (separates : ∀ x y : σ, x≠y → ∃ T∈L, ¬(x∈T ↔ y∈T)) : ∃ z, {z}∈L := by
  classical
  obtain ⟨S,hS,minimal⟩ := Finset.exists_min_image L Finset.card live
  have one : S.card=1 := by
    have pos := Finset.card_pos.mpr (proper S hS)
    by_contra bad
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (by omega : 1<S.card)
    obtain ⟨T,hT,sep⟩ := separates x y ne
    rcases lam S hS T hT with sub|sub|dis
    · exact sep ⟨fun _ => sub hy, fun _ => sub hx⟩
    · have eq := Finset.eq_of_subset_of_card_le sub (minimal T hT)
      subst T
      exact sep ⟨fun _ => hy,fun _ => hx⟩
    · exact sep ⟨fun tx => (Finset.disjoint_left.mp dis hx tx).elim,
        fun ty => (Finset.disjoint_left.mp dis hy ty).elim⟩
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp one
  exact ⟨z,hS⟩

/-- At most 3n-6 oriented shores of a compatible split family on
n≥3 states have more than one point. Each split is rooted away from o. -/
theorem nonsingleton_shores_le (o : σ) (L : Finset (Finset σ))
    (large : 3≤Fintype.card σ) (proper : ∀ T∈L, T.Nonempty ∧ o∉T) (lam : Laminar L) :
    ((shores L).filter (fun S => S.card≠1)).card + 6 ≤ 3*Fintype.card σ := by
  classical
  let U := (Finset.univ : Finset σ).erase o
  have uc : U.card = Fintype.card σ-1 := by simp [U]
  have ui : 1<U.card := by omega
  have root (T : Finset σ) (t : T∈L) : T⊆U := fun q h =>
    Finset.mem_erase.mpr ⟨fun eq => (proper T t).2 (eq ▸ h),Finset.mem_univ _⟩
  let I := L.filter (fun T => 1<T.card ∧ T≠U)
  have un : U∉I := by simp [I]
  have cnt := laminar_internal_count U (insert U I) (Finset.card_pos.mp (by omega)) (by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl|t
    · exact fun _ h => h
    · exact root T (Finset.mem_filter.mp t).1) (by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl|t
    · exact ui
    · exact (Finset.mem_filter.mp t).2.1) (by
    intro T hT R hR
    rcases Finset.mem_insert.mp hT with rfl|t
    · rcases Finset.mem_insert.mp hR with rfl|r
      · exact Or.inl (fun _ h => h)
      · exact Or.inr (Or.inl (root R (Finset.mem_filter.mp r).1))
    · rcases Finset.mem_insert.mp hR with rfl|r
      · exact Or.inl (root T (Finset.mem_filter.mp t).1)
      · exact lam T (Finset.mem_filter.mp t).1 R (Finset.mem_filter.mp r).1)
  rw [Finset.card_insert_of_notMem un] at cnt
  let co := (Finset.univ : Finset σ).image (fun z => (Finset.univ : Finset σ).erase z)
  have coMem (q : σ) : (Finset.univ : Finset σ).erase q∈co :=
    Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
  have cover : (shores L).filter (fun S => S.card≠1) ⊆ (co∪I)∪I.image (fun T => Tᶜ) := by
    intro S hS
    obtain ⟨hs,ns⟩ := Finset.mem_filter.mp hS
    rcases Finset.mem_union.mp hs with t|comp
    · apply Finset.mem_union_left
      by_cases eq : S=U
      · exact Finset.mem_union_left _ (eq ▸ coMem o)
      · have pos := Finset.card_pos.mpr (proper S t).1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨t,by omega,eq⟩)
    · obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp comp
      by_cases sing : T.card=1
      · obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp sing
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa only [Finset.compl_singleton] using coMem z))
      · have pos := Finset.card_pos.mpr (proper T t).1
        have neq : T≠U := by
          intro eq
          apply ns
          simp [eq,U,Finset.compl_erase]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨t,by omega,neq⟩,rfl⟩)
  have bound := Finset.card_le_card cover
  have a := Finset.card_union_le (co∪I) (I.image (fun T => Tᶜ))
  have b := Finset.card_union_le co I
  have c : co.card≤Fintype.card σ := Finset.card_image_le
  have d : (I.image (fun T => Tᶜ)).card≤I.card := Finset.card_image_le
  omega

/-- A strongly connected synchronizing DFA with an invariant,
separating compatible split family has reset threshold at most 3n-5. -/
theorem reset_with_compatible_cuts (M : DFA α σ) (sync : M.IsSynchronizing)
    (strong : ∀ x y, ∃ u : List α, M.evalFrom x u=y) (o : σ) (L : Finset (Finset σ))
    (large : 3≤Fintype.card σ) (live : L.Nonempty) (proper : ∀ T∈L, T.Nonempty ∧ o∉T)
    (lam : Laminar L) (separates : ∀ x y : σ, x≠y → ∃ T∈L, ¬(x∈T ↔ y∈T))
    (closed : ∀ S∈shores L, ∀ a, (pre M a S).Nonempty → pre M a S≠Finset.univ → pre M a S∈shores L) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length+5≤3*Fintype.card σ := by
  classical
  let A := (shores L).filter (fun S => S.card=1)
  obtain ⟨q,hq⟩ := laminar_has_singleton L live (fun T t => (proper T t).1) lam separates
  obtain ⟨v,r,hr⟩ := sync
  obtain ⟨u,hu⟩ := strong r q
  obtain ⟨w,hw,wl⟩ := reset_from_shores M A (shores L) 0 (Finset.filter_subset _ _) (by
    intro T t
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp t).2
    exact ⟨[],by simp,z,by simp⟩) closed (by
    refine ⟨{q},Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hq,by simp⟩,v++u,?_⟩
    intro x
    simp [DFA.evalFrom_of_append,hr,hu])
  have count := nonsingleton_shores_le o L large proper lam
  have eq : shores L\A = (shores L).filter (fun S => S.card≠1) := by ext S; simp [A]; tauto
  rw [eq] at wl
  exact ⟨w,hw,by omega⟩

/-- A run of consecutive points of the specified successor map. -/
def arc (c : σ→σ) (q : σ) (k : ℕ) : Finset σ :=
  (Finset.range k).image (fun i => c^[i] q)

/-- Each allowed size contributes at most n arcs in a fixed order. -/
theorem arc_count (c : σ→σ) (B : Finset (Finset σ)) (low width : ℕ)
    (covers : ∀ S∈B, ∃ q, S=arc c q S.card)
    (sizes : ∀ S∈B, low≤S.card ∧ S.card<low+width) : B.card≤Fintype.card σ*width := by
  classical
  let f (p : σ×Fin width) := arc c p.1 (low+p.2.val)
  have sub : B⊆Finset.univ.image f := by
    intro S hS
    obtain ⟨q,hq⟩ := covers S hS
    obtain ⟨lo,hi⟩ := sizes S hS
    let k : Fin width := ⟨S.card-low,by omega⟩
    refine Finset.mem_image.mpr ⟨(q,k),Finset.mem_univ _,?_⟩
    change arc c q (low+(S.card-low))=S
    rwa [show low+(S.card-low)=S.card by omega,eq_comm]
  have count := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa using count

/-- One reachable singleton in a backward-invariant family of circular
arcs suffices for the full square bound. -/
theorem reset_with_circular_singleton (M : DFA α σ) (c : σ→σ) (B : Finset (Finset σ))
    (large : 2≤Fintype.card σ) (proper : ∀ S∈B, 0<S.card ∧ S.card<Fintype.card σ)
    (covers : ∀ S∈B, ∃ q, S=arc c q S.card)
    (closed : ∀ S∈B, ∀ a, (pre M a S).Nonempty → pre M a S≠Finset.univ → pre M a S∈B)
    (can : ∃ q, {q}∈B ∧ ∃ u : List α, ∀ x, M.evalFrom x u=q) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card σ-1)^2 := by
  classical
  let A := B.filter (fun T => T.card=1)
  obtain ⟨q,hq,u,hu⟩ := can
  obtain ⟨w,hw,wl⟩ := reset_from_shores M A B 0 (Finset.filter_subset _ _) (by
    intro T t
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp t).2
    exact ⟨[],by simp,z,by simp⟩) closed
      ⟨{q},Finset.mem_filter.mpr ⟨hq,by simp⟩,u,fun x => by simp [hu x]⟩
  have count := arc_count c (B\A) 2 (Fintype.card σ-2)
    (fun S hs => covers S (Finset.mem_sdiff.mp hs).1) (by
      intro S hs
      obtain ⟨t,absent⟩ := Finset.mem_sdiff.mp hs
      have ne : S.card≠1 := fun eq => absent (Finset.mem_filter.mpr ⟨t,eq⟩)
      obtain ⟨pos,lt⟩ := proper S t
      omega)
  have eq : Fintype.card σ=Fintype.card σ-2+2 := by omega
  have eq' : Fintype.card σ-1=Fintype.card σ-2+1 := by omega
  refine ⟨w,hw,?_⟩
  calc w.length ≤ Fintype.card σ*(Fintype.card σ-2)+1 := by omega
       _ = (Fintype.card σ-1)^2 := by
          rw [eq']
          generalize Fintype.card σ-2=k at eq ⊢
          rw [eq]; ring

/-- With both singleton and cosingleton shores missing, the unused
arc sizes leave n+1 letters for resetting one reachable shore. -/
theorem reset_with_circular_short_shore (M : DFA α σ) (c : σ→σ) (B : Finset (Finset σ))
    (large : 3≤Fintype.card σ) (sizes : ∀ S∈B, 2≤S.card ∧ S.card+2≤Fintype.card σ)
    (covers : ∀ S∈B, ∃ q, S=arc c q S.card)
    (closed : ∀ S∈B, ∀ a, (pre M a S).Nonempty → pre M a S≠Finset.univ → pre M a S∈B)
    (can : ∃ T∈B, Cheap M (Fintype.card σ+1) T ∧ ∃ u : List α, ∀ x, M.evalFrom x u∈T) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length≤(Fintype.card σ-1)^2 := by
  classical
  obtain ⟨T,t,cheap,u,hu⟩ := can
  obtain ⟨w,hw,wl⟩ := reset_from_shores M {T} B (Fintype.card σ+1)
    (Finset.singleton_subset_iff.mpr t) (by simpa using cheap) closed
    ⟨T,by simp,u,hu⟩
  rw [Finset.sdiff_singleton_eq_erase,Finset.card_erase_of_mem t] at wl
  have count := arc_count c B 2 (Fintype.card σ-3) covers (by
    intro S hs
    have := sizes S hs
    omega)
  have eq : Fintype.card σ=Fintype.card σ-3+3 := by omega
  have eq' : Fintype.card σ-1=Fintype.card σ-3+2 := by omega
  have pos := Finset.card_pos.mpr (show B.Nonempty from ⟨T,t⟩)
  refine ⟨w,hw,?_⟩
  calc w.length ≤ Fintype.card σ*(Fintype.card σ-3)+(Fintype.card σ+1) := by omega
       _ = (Fintype.card σ-1)^2 := by
          rw [eq']
          generalize Fintype.card σ-3=k at eq ⊢
          rw [eq]; ring

/-- With k surviving tests among m labels, one can kill a test in at
most m-k+1 letters. The total charge sums these successive costs. -/
def charge (m : ℕ) : ℕ→ℕ
  | 0 => 0
  | k+1 => charge m k + (m-k)

private theorem charge_mono (m : ℕ) : Monotone (charge m) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem charge_formula (m d : ℕ) (small : d≤m) :
    2*charge m d+d*d=2*m*d+d := by
  induction d with
  | zero => simp [charge]
  | succ k ih =>
    have prev := ih (by omega)
    have sub : m-k+k=m := by omega
    simp only [charge]
    nlinarith

omit [Fintype σ] [DecidableEq σ] in
private theorem observe_killed (M : DFA α σ) (sync : M.IsSynchronizing)
    (C : τ→Finset σ) (next : τ→α→Option τ) (proper : ∀ t, ∃ x∈C t, ∃ y, y∉C t)
    (pull : ∀ t a x y, observe C (next t a) x y ↔ (M.step x a∈C t ↔ M.step y a∈C t)) :
    ∀ t, ∃ u, (dual next).evalFrom (some t) u=none := by
  obtain ⟨w,z,hw⟩ := sync
  intro t
  refine ⟨w.reverse,?_⟩
  cases eq : (dual next).evalFrom (some t) w.reverse with
  | none => rfl
  | some j =>
    obtain ⟨x,hx,y,hy⟩ := proper j
    have h := (read_dual M C next pull (some t) w.reverse x y).mpr
      (by simp only [List.reverse_reverse,hw]; rfl)
    rw [eq] at h
    exact False.elim (hy (h.mp hx))

omit [Fintype σ] [DecidableEq σ] in
/-- A separating selection of d cuts from an invariant system of m cuts
gives a reset word of length at most d(2m-d+1)/2. -/
theorem reset_with_separating_tests [Fintype τ] [DecidableEq τ] (M : DFA α σ)
    (sync : M.IsSynchronizing) (C : τ→Finset σ) (next : τ→α→Option τ)
    (proper : ∀ t, ∃ x∈C t, ∃ y, y∉C t)
    (pull : ∀ t a x y, observe C (next t a) x y ↔ (M.step x a∈C t ↔ M.step y a∈C t))
    (P : Finset τ) (sep : ∀ x y : σ, (∀ t∈P, x∈C t ↔ y∈C t) → x=y) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length≤charge (Fintype.card τ) P.card := by
  classical
  let D := dual next
  let emb : τ ↪ Option τ := ⟨some,Option.some_injective _⟩
  let family := (Finset.univ : Finset τ).map emb
  have sink (v : List α) : D.evalFrom none v=none := by
    induction v with
    | nil => rfl
    | cons a v ih => exact ih
  have kill (Q : Finset τ) : ∃ u : List α, (∀ t∈Q, D.evalFrom (some t) u=none) ∧
      u.length≤charge (Fintype.card τ) Q.card := by
    generalize eq : Q.card=k
    induction k using Nat.strong_induction_on generalizing Q with
    | h k ih =>
      by_cases live : Q.Nonempty
      · obtain ⟨t,ht⟩ := live
        obtain ⟨p,hp⟩ := observe_killed M sync C next proper pull t
        obtain ⟨q,hq,v,vanish,vl⟩ := short_productive_path D (Q.map emb) family (·=none)
          ⟨some t,Finset.mem_map.mpr ⟨t,ht,rfl⟩,p,hp⟩ (by
            intro _ _ u _ no _
            cases eg : D.evalFrom _ u with
            | none => exact False.elim (no eg)
            | some j => exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
        let g (t : τ) := D.evalFrom (some t) v
        let image := Q.image g
        have gone : none∈image := Finset.mem_image.mpr ⟨j,hj,vanish⟩
        have cnt := Finset.card_eraseNone_of_mem gone
        have upper : image.card≤Q.card := Finset.card_image_le
        have pos := Finset.card_pos.mpr (show Q.Nonempty from ⟨t,ht⟩)
        have shorter : image.eraseNone.card<k := by omega
        obtain ⟨u,hu,ul⟩ := ih _ shorter image.eraseNone rfl
        have prev := charge_mono (Fintype.card τ) (show image.eraseNone.card≤k-1 by omega)
        rw [Finset.card_sdiff_of_subset (Finset.map_subset_map.mpr (Finset.subset_univ Q))] at vl
        simp only [Finset.card_map,Finset.card_univ] at vl
        have hi := Finset.card_le_univ Q
        refine ⟨v++u,?_,?_⟩
        · intro x hx
          rw [DFA.evalFrom_of_append]
          cases state : D.evalFrom (some x) v with
          | none => exact sink u
          | some i => exact hu i (Finset.mem_eraseNone.mpr (Finset.mem_image.mpr ⟨x,hx,state⟩))
        · cases k with
          | zero => omega
          | succ k =>
            simp only [Nat.succ_sub_one] at prev
            simp only [List.length_append,charge]
            omega
      · have emp := Finset.not_nonempty_iff_eq_empty.mp live
        exact ⟨[],by simp [emp],Nat.zero_le _⟩
  obtain ⟨w,hw,wl⟩ := kill P
  refine ⟨w.reverse,⟨M.evalFrom M.start w.reverse,?_⟩,by simpa only [List.length_reverse] using wl⟩
  intro x
  apply sep
  intro t ht
  apply (read_dual M C next pull (some t) w x M.start).mp
  change observe C (D.evalFrom (some t) w) x M.start
  rw [hw t ht]
  trivial

omit [Fintype σ] [DecidableEq σ] in
/-- Every invariant separating split system contains the kernel split
of every rank-two word, regardless of how the system was chosen. -/
theorem rank_two_kernel_required (M : DFA α σ) (C : τ→Finset σ) (next : τ→α→Option τ)
    (pull : ∀ t a x y, observe C (next t a) x y ↔ (M.step x a∈C t ↔ M.step y a∈C t))
    (sep : ∀ x y : σ, x≠y → ∃ t, ¬(x∈C t ↔ y∈C t))
    (w : List α) (a b : σ) (different : M.evalFrom a w≠M.evalFrom b w)
    (rank : ∀ x, M.evalFrom x w=M.evalFrom a w ∨ M.evalFrom x w=M.evalFrom b w) :
    ∃ j, ∀ x y, (x∈C j ↔ y∈C j) ↔ M.evalFrom x w=M.evalFrom y w := by
  obtain ⟨t,opposite⟩ := sep _ _ different
  have read (x y : σ) := read_dual M C next pull (some t) w.reverse x y
  simp only [List.reverse_reverse] at read
  cases h : (dual next).evalFrom (some t) w.reverse with
  | none =>
    have eq := read a b
    rw [h] at eq
    exact (opposite (eq.mp trivial)).elim
  | some j =>
    refine ⟨j,fun x y => ?_⟩
    have eq := read x y
    rw [h] at eq
    change (x∈C j ↔ y∈C j) ↔ (M.evalFrom x w∈C t ↔ M.evalFrom y w∈C t) at eq
    rw [eq]
    constructor
    · intro same
      rcases rank x with ex|ex <;> rcases rank y with ey|ey <;> rw [ex,ey] at same ⊢
      · exact (opposite same).elim
      · exact (opposite same.symm).elim
    · intro same
      rw [same]

end CernyProgress.TwoSidedCuts

namespace CernyProgress.StoppingImages

open scoped Classical
open TwoSidedCuts
variable {α σ : Type*} [Fintype σ] [DecidableEq σ]

def imageOf (M : DFA α σ) (w : List α) : Finset σ := Finset.univ.image (fun x => M.evalFrom x w)

private def forward (M : DFA α σ) : DFA α (Finset σ) where
  step T a := T.image (fun q => M.step q a)
  start := Finset.univ
  accept := ∅

private theorem freads (M : DFA α σ) (T : Finset σ) (w : List α) :
    (forward M).evalFrom T w=T.image (fun q => M.evalFrom q w) := by
  induction w generalizing T with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons,ih]
    change (T.image _).image _ = _
    rw [Finset.image_image]
    rfl

def wordPre (M : DFA α σ) (T : Finset σ) (w : List α) : Finset σ :=
  Finset.univ.filter (fun q => M.evalFrom q w∈T)

private theorem mem_wordPre (M : DFA α σ) (T : Finset σ) (w : List α) (q : σ) :
    q∈wordPre M T w ↔ M.evalFrom q w∈T :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

private theorem stable_pre (M : DFA α σ) (B : Finset (Finset σ))
    (closed : ∀ S∈B, ∀ a, (pre M a S).Nonempty → pre M a S≠Finset.univ → pre M a S∈B)
    (T : Finset σ) (t : T∈B) (w : List α) :
    wordPre M T w∈B ∨ wordPre M T w=∅ ∨ wordPre M T w=Finset.univ := by
  induction w with
  | nil =>
    left
    have eq : wordPre M T []=T := by ext z; exact mem_wordPre M T [] z
    rwa [eq]
  | cons a w ih =>
    have eq : wordPre M T (a::w)=pre M a (wordPre M T w) := by
      ext z
      rw [mem_wordPre,DFA.evalFrom_cons]
      exact (mem_wordPre M T w (M.step z a)).symm.trans
        ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,fun h => (Finset.mem_filter.mp h).2⟩
    rw [eq]
    rcases ih with inside|zero|all
    · by_cases z : pre M a (wordPre M T w)=∅
      · exact Or.inr (Or.inl z)
      by_cases u : pre M a (wordPre M T w)=Finset.univ
      · exact Or.inr (Or.inr u)
      exact Or.inl (closed _ inside a (Finset.nonempty_iff_ne_empty.mpr z) u)
    · simp [zero,pre]
    · simp [all,pre]

/-- An image that meets one shore in exactly one state gives a cheap
suffix for the pullback of that shore. Count the forward images until
this first occurs and then count the backward shores to complete a reset. -/
theorem reset_from_stopping_images (M : DFA α σ) (sync : M.IsSynchronizing)
    (strong : ∀ x y, ∃ u : List α, M.evalFrom x u=y) (B N : Finset (Finset σ))
    (closed : ∀ S∈B, ∀ a, (pre M a S).Nonempty → pre M a S≠Finset.univ → pre M a S∈B)
    (missing : ∀ w, (imageOf M w).card≠1 → (∀ T∈B, ((imageOf M w)∩T).card≠1) → imageOf M w∈N) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length≤N.card+B.card := by
  classical
  let : Nonempty σ := ⟨M.start⟩
  let goal (R : Finset σ) := R.card=1 ∨ ∃ T∈B, (R∩T).card=1
  let D := forward M
  have calcImage (w : List α) : D.evalFrom Finset.univ w=imageOf M w := freads _ _ _
  have emptyImage : imageOf M []=Finset.univ := by simp [imageOf]
  obtain ⟨reset,z,hz⟩ := sync
  have finish : goal (D.evalFrom Finset.univ reset) := by
    left
    have eq : imageOf M reset={z} := by ext x; simp [imageOf,hz,eq_comm]
    rw [calcImage,eq,Finset.card_singleton]
  have seed : ∃ v : List α, goal (imageOf M v) ∧ v.length≤N.card := by
    by_cases g : goal Finset.univ
    · exact ⟨[],emptyImage ▸ g,Nat.zero_le _⟩
    have keep (w : List α) (no : ¬goal (imageOf M w)) : imageOf M w∈N :=
      missing w (fun h => no (Or.inl h)) (fun T t h => no (Or.inr ⟨T,t,h⟩))
    have full : Finset.univ∈N := emptyImage ▸ keep [] (emptyImage ▸ g)
    obtain ⟨R,hR,w,hw,wl⟩ := short_productive_path D {Finset.univ} N goal
      ⟨Finset.univ,by simp,reset,finish⟩ (by
        intro R hR u _ no _
        obtain rfl := Finset.mem_singleton.mp hR
        rw [calcImage] at no ⊢
        exact keep u no)
    obtain rfl := Finset.mem_singleton.mp hR
    rw [Finset.sdiff_singleton_eq_erase,Finset.card_erase_of_mem full] at wl
    have pos := Finset.card_pos.mpr (show N.Nonempty from ⟨_,full⟩)
    exact ⟨w,calcImage w ▸ hw,by omega⟩
  obtain ⟨v,exposed,vl⟩ := seed
  have belongs (x : σ) : M.evalFrom x v∈imageOf M v :=
    Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  by_cases small : (imageOf M v).card=1
  · obtain ⟨q,single⟩ := Finset.card_eq_one.mp small
    exact ⟨v,⟨q,fun x => Finset.mem_singleton.mp (single ▸ belongs x)⟩,by omega⟩
  obtain ⟨T,t,one⟩ := exposed.resolve_left small
  obtain ⟨q,single⟩ := Finset.card_eq_one.mp one
  have unique (x : σ) (inside : M.evalFrom x v∈T) : M.evalFrom x v=q :=
    Finset.mem_singleton.mp (single ▸ Finset.mem_inter.mpr ⟨belongs x,inside⟩)
  have hit : q∈imageOf M v∩T := single ▸ Finset.mem_singleton_self _
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hit).1
  let E := wordPre M T v
  have xe : x∈E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx ▸ (Finset.mem_inter.mp hit).2⟩
  have real : E≠Finset.univ := by
    intro all
    apply small
    have eq : imageOf M v={q} := by
      apply Finset.Subset.antisymm
      · intro y hy
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
        have pe : p∈E := all ▸ Finset.mem_univ _
        exact Finset.mem_singleton.mpr (unique p (Finset.mem_filter.mp pe).2)
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hit).1
    rw [eq,Finset.card_singleton]
  have e : E∈B := (stable_pre M B closed T t v).resolve_right (by
    rintro (zero|univ)
    · exact (Finset.nonempty_iff_ne_empty.mp (show E.Nonempty from ⟨x,xe⟩)) zero
    · exact real univ)
  have cheap : Cheap M v.length E := ⟨v,le_rfl,q,fun p hp => unique p (Finset.mem_filter.mp hp).2⟩
  obtain ⟨u,hu⟩ := strong z x
  obtain ⟨w,hw,wl⟩ := reset_from_shores M {E} B v.length (Finset.singleton_subset_iff.mpr e)
    (by simpa using cheap) closed (by
      refine ⟨E,by simp,reset++u,?_⟩
      intro p
      simpa only [DFA.evalFrom_of_append,hz,hu] using xe)
  rw [Finset.sdiff_singleton_eq_erase,Finset.card_erase_of_mem e] at wl
  have pos := Finset.card_pos.mpr (show B.Nonempty from ⟨E,e⟩)
  exact ⟨w,hw,by omega⟩

/-- If the two-point shores form a connected graph, only the full image
can precede the first exposed output state. -/
theorem reset_with_connected_pair_shores (M : DFA α σ) (sync : M.IsSynchronizing)
    (strong : ∀ x y, ∃ u : List α, M.evalFrom x u=y) (B : Finset (Finset σ))
    (closed : ∀ S∈B, ∀ a, (pre M a S).Nonempty → pre M a S≠Finset.univ → pre M a S∈B)
    (connected : ∀ R : Finset σ, R.Nonempty → R≠Finset.univ → ∃ x∈R, ∃ y, y∉R ∧ {x,y}∈B) :
    ∃ w, M.IsSynchronizingWord w ∧ w.length≤B.card+1 := by
  classical
  obtain ⟨w,hw,wl⟩ := reset_from_stopping_images M sync strong B {Finset.univ} closed (by
    intro v _ stop
    apply Finset.mem_singleton.mpr
    by_contra notFull
    have live : (imageOf M v).Nonempty := ⟨M.evalFrom M.start v,
      Finset.mem_image.mpr ⟨M.start,Finset.mem_univ _,rfl⟩⟩
    obtain ⟨x,hx,y,hy,edge⟩ := connected _ live notFull
    apply stop _ edge
    have eq : imageOf M v∩{x,y}={x} := by ext z; simp; aesop
    rw [eq,Finset.card_singleton])
  simp only [Finset.card_singleton] at wl
  exact ⟨w,hw,by omega⟩

end CernyProgress.StoppingImages

#print axioms CernyProgress.TwoSidedCuts.short_productive_path
#print axioms CernyProgress.TwoSidedCuts.reset_from_shores
#print axioms CernyProgress.TwoSidedCuts.reset_from_both_shores
#print axioms CernyProgress.TwoSidedCuts.laminar_internal_count
#print axioms CernyProgress.TwoSidedCuts.laminar_has_singleton
#print axioms CernyProgress.TwoSidedCuts.nonsingleton_shores_le
#print axioms CernyProgress.TwoSidedCuts.reset_with_compatible_cuts
#print axioms CernyProgress.TwoSidedCuts.arc_count
#print axioms CernyProgress.TwoSidedCuts.reset_with_circular_singleton
#print axioms CernyProgress.TwoSidedCuts.reset_with_circular_short_shore
#print axioms CernyProgress.TwoSidedCuts.charge_formula
#print axioms CernyProgress.TwoSidedCuts.reset_with_separating_tests
#print axioms CernyProgress.TwoSidedCuts.rank_two_kernel_required
#print axioms CernyProgress.StoppingImages.reset_from_stopping_images
#print axioms CernyProgress.StoppingImages.reset_with_connected_pair_shores
