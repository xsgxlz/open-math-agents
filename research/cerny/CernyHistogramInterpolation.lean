import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

noncomputable section
namespace CernyProgress.HistogramInterpolation

open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

def step (i : ι) (x : ι→ℤ) : ι→ℤ := fun j => x j+if j=i then 1 else 0
def difference (i : ι) (F : (ι→ℤ)→ℝ) (x : ι→ℤ) := F (step i x)-F x

/-- Total-degree filtration by iterated forward differences. -/
def Degree : ℕ → ((ι→ℤ)→ℝ) → Prop
  | 0, F => ∀ i x, F (step i x)=F x
  | d+1, F => ∀ i, Degree d (difference i F)

theorem degree_const (d : ℕ) (c : ℝ) : Degree (ι:=ι) d (fun _ => c) := by
  induction d generalizing c with
  | zero => intro i x; rfl
  | succ d ih =>
    intro i
    have e : difference (ι:=ι) i (fun _ => c)=(fun _ => 0) := by funext; exact sub_self c
    rw [e]; exact ih 0

theorem degree_add (d : ℕ) (F G : (ι→ℤ)→ℝ) (hF : Degree d F) (hG : Degree d G) :
    Degree d (fun x => F x+G x) := by
  induction d generalizing F G with
  | zero => intro i x; exact congrArg₂ (·+·) (hF i x) (hG i x)
  | succ d ih =>
    intro i
    have eq : difference i (fun x => F x+G x) =
        (fun x => difference i F x+difference i G x) := by
      funext x; unfold difference; ring
    rw [eq]
    exact ih _ _ (hF i) (hG i)

theorem degree_scale (d : ℕ) (c : ℝ) (F : (ι→ℤ)→ℝ) (h : Degree d F) :
    Degree d (fun x => c*F x) := by
  induction d generalizing F with
  | zero => intro i x; exact congrArg (c*·) (h i x)
  | succ d ih =>
    intro i
    have eq : difference i (fun x => c*F x)=(fun x => c*difference i F x) := by
      funext x; unfold difference; ring
    rw [eq]; exact ih _ (h i)

/-- Multiplication by an affine factor increases the degree by at most one.
Together with constants and addition this covers arbitrary ordinary
polynomials in the histogram coordinates after affine substitution. -/
theorem degree_affine_product (d : ℕ) (L F : (ι→ℤ)→ℝ) (slope : ι→ℝ)
    (linear : ∀ i x, L (step i x)=L x+slope i) (h : Degree d F) :
    Degree (d+1) (fun x => L x*F x) := by
  induction d generalizing L F slope with
  | zero =>
    intro i
    have eq : difference i (fun x => L x*F x)=(fun x => slope i*F x) := by
      funext x
      change L (step i x)*F (step i x)-L x*F x=_
      rw [linear,h i x]; ring
    rw [eq]; exact degree_scale 0 _ _ h
  | succ d ih =>
    intro i
    have eq : difference i (fun x => L x*F x)=
        (fun x => (L x+slope i)*difference i F x+slope i*F x) := by
      funext x
      change L (step i x)*F (step i x)-L x*F x=(L x+slope i)*(F (step i x)-F x)+slope i*F x
      rw [linear]; ring
    rw [eq]
    apply degree_add
    · apply ih (fun x => L x+slope i) _ slope _ (h i)
      intro j x; rw [linear]; ring
    · exact degree_scale _ _ _ h

def corner (T : Finset ι) : ι→ℤ := fun i => if i∈T then -1 else 0
def embed (x : ι→ℕ) : ι→ℤ := fun i => (x i:ℤ)

private theorem from_differences (F : (ι→ℤ)→ℝ) (base : F (corner ∅)=0)
    (diff : ∀ i T, difference i F (corner T)=0) (T : Finset ι) : F (corner T)=0 := by
  induction T using Finset.induction_on with
  | empty => exact base
  | insert a T ha ih =>
    have hop : step a (corner (insert a T))=corner T := by
      funext j
      by_cases eq : j=a
      · subst j; simp [step,corner,ha]
      · simp [step,corner,eq]
    have z := diff a (insert a T)
    unfold difference at z
    rw [hop,ih] at z
    exact (sub_eq_zero.mp z).symm

/-- Values on the nonnegative integer simplex of size d determine the
value at the all-minus-one corner, and at each of its coordinate faces. -/
theorem zero_at_corner [Fintype ι] (d : ℕ) (F : (ι→ℤ)→ℝ) (deg : Degree d F)
    (grid : ∀ x : ι→ℕ, (∑ i, x i)≤d → F (embed x)=0) (T : Finset ι) :
    F (corner T)=0 := by
  have base : F (corner ∅)=0 := by
    have z := grid (fun _ => 0) (by simp)
    have eq : corner (∅ : Finset ι)=embed (fun _ => 0) := by funext j; simp [corner,embed]
    exact eq.symm ▸ z
  induction d generalizing F T with
  | zero =>
    apply from_differences F base _ T
    intro i U
    exact sub_eq_zero.mpr (deg i (corner U))
  | succ d ih =>
    apply from_differences F base _ T
    intro i U
    apply ih (difference i F) (deg i)
    · intro x hx
      let y (j : ι) := x j+if j=i then 1 else 0
      have sy : (∑ j,y j)=(∑ j,x j)+1 := by simp [y,Finset.sum_add_distrib]
      have ey : embed y=step i (embed x) := by
        funext j; by_cases h : j=i <;> simp [embed,y,step,h]
      rw [difference,←ey,grid y (by omega),grid x (by omega),sub_self]
    · have x₀ : (∑ j : ι,(if j=i then 1 else 0 : ℕ))=1 := by simp
      have eq : step i (corner ∅)=embed (fun j => if j=i then 1 else 0) := by
        funext j; by_cases h : j=i <;> simp [step,corner,embed,h]
      rw [difference,eq,grid _ (by omega),base,sub_self]

end CernyProgress.HistogramInterpolation

#print axioms CernyProgress.HistogramInterpolation.degree_const
#print axioms CernyProgress.HistogramInterpolation.degree_add
#print axioms CernyProgress.HistogramInterpolation.degree_scale
#print axioms CernyProgress.HistogramInterpolation.degree_affine_product
#print axioms CernyProgress.HistogramInterpolation.zero_at_corner
