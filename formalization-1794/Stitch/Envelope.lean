import Stitch.Partition
import Stitch.Cover
/-!
A finite statement on the eleven coarse segments. For each segment and
Bernstein index a different feasible payoff vector is allowed.
-/
namespace Stitch.Envelope
open Static Partition
noncomputable section

def kernels (d : Partition.Mass) (ι : ℝ) (s : Seg) : Fin 3 → Kernel :=
  Static.controls (fast s) (h s * ι) (x s) (h s) (d.prior s) (d.l s) (d.u s)

def control (j d : Partition.Mass) (p : Param) (s : Seg) (k : Fin 3) : V8 :=
  coeff p (kernels j 1 s k) (kernels d 0 s k)

def score (j d : Partition.Mass) (y : Seg → Fin 3 → V8) (z a : ℝ) (p : Param) :=
  (a-p.am)*Endgame.cap z*d.total +
  (∑ s, ∑ k, dot (control j d p s k) (y s k) / 3) -
  r*(2-p.m+a)

def limit : ℝ := -(1/10^6) + 1000*Endgame.ρ

def exactParam (a b : ℝ) : Param :=
  let m := Endgame.mixMass a b
  let t := Freeze.theta a b
  ⟨m,m*t,a*m,a*(m*t)⟩

def pointBound (a b z : ℝ) (j d : Partition.Mass) : Prop :=
  ∀ y : Seg → Fin 3 → V8, (∀ s k, InCube (y s k) ∧
      Feasible (pointRows b z) Endgame.ρ (y s k)) →
    score j d y z a (exactParam a b) ≤ limit

def normalized (j d : Partition.Mass) : Prop :=
  j.nn ∧ d.nn ∧ j.total + d.total = 1

def pointwise : Prop :=
  ∀ a b z, Endgame.slope a → Endgame.slope b → Endgame.slope z →
    ∃ j d : Partition.Mass, normalized j d ∧ pointBound a b z j d

def rows (B : Cover.Box) := boxRows B.b₀ B.b₁ B.z₀ B.z₁

/-- A functional of a,m,c,am,ac. It is affine only with the comparison
box, the two mass vectors and the payoff array fixed. -/
def linearize (F : ℝ → Param → ℝ) : Functional :=
  let o := F 0 ⟨0,0,0,0⟩
  ⟨o, F 1 ⟨0,0,0,0⟩-o, F 0 ⟨1,0,0,0⟩-o, F 0 ⟨0,1,0,0⟩-o,
    F 0 ⟨0,0,1,0⟩-o, F 0 ⟨0,0,0,1⟩-o⟩

def applyL (f : Functional) (a : ℝ) (p : Param) :=
  f.const + f.a*a + f.m*p.m + f.c*p.c + f.am*p.am + f.ac*p.ac

theorem lin_dot (j d : Kernel) (y : V8) (p : Param) :
    dot (coeff p j d) y / 3 =
      applyL (linearize fun _ p => dot (coeff p j d) y / 3) 0 p := by
  simp only [applyL, linearize, coeff, dot]
  ring


def affine (F : ℝ → Param → ℝ) :=
  ∀ a p, F a p = applyL (linearize F) a p

theorem aff_add {f g : ℝ → Param → ℝ} (hf : affine f) (hg : affine g) :
    affine (fun a p => f a p + g a p) := by
  intro a p
  change f a p + g a p = _
  rw [hf a p, hg a p]
  simp only [applyL, linearize]
  ring

theorem aff_sum {ι : Type} [Fintype ι] (f : ι → ℝ → Param → ℝ)
    (hf : ∀ i, affine (f i)) : affine (fun a p => ∑ i, f i a p) := by
  intro a p
  calc
    _ = ∑ i, applyL (linearize (f i)) a p :=
      Finset.sum_congr rfl (fun i _ => hf i a p)
    _ = _ := by
      simp only [linearize, applyL, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]

theorem score_affine (j d : Partition.Mass) (y : Seg → Fin 3 → V8) (z : ℝ) :
    affine (score j d y z) := by
  have hh : affine (fun a p => (a-p.am)*Endgame.cap z*d.total - r*(2-p.m+a)) := by
    intro a p
    simp only [linearize, applyL]
    ring
  have hf (s : Seg) (k : Fin 3) :
      affine (fun _ p => dot (control j d p s k) (y s k) / 3) := by
    intro a p
    have he := lin_dot (kernels j 1 s k) (kernels d 0 s k) (y s k) p
    simpa only [control, linearize, applyL, sub_self, zero_mul, add_zero] using he
  have he : score j d y z =
      (fun a p => ((a-p.am)*Endgame.cap z*d.total - r*(2-p.m+a)) +
       ∑ s, ∑ k, dot (control j d p s k) (y s k)/3) := by
    funext a p
    unfold score
    ring
  rw [he]
  exact aff_add hh (aff_sum _ fun s => aff_sum _ (hf s))


theorem mono_cap (j d : Partition.Mass) (y : Seg → Fin 3 → V8)
    {A b z z₁ : ℝ} (hz : z ≤ z₁) (hA : Endgame.slope A) (hd : d.nn) :
    score j d y z A (exactParam A b) ≤ score j d y z₁ A (exactParam A b) := by
  have hpos : 0 ≤ A := (show (0:ℝ) ≤ q by norm_num [q, R, r]).trans hA.1
  have hd0 : 0 ≤ d.total := Finset.sum_nonneg fun s _ => add_nonneg (hd s).1 (hd s).2
  have hg : 0 ≤ A-(exactParam A b).am := by
    change 0 ≤ A - A*(1-Freeze.gamma A b)
    linarith only [mul_nonneg hpos (Freeze.gamma_unit A b).1]
  have hc : Endgame.cap z ≤ Endgame.cap z₁ :=
    min_le_min le_rfl (sub_le_sub (mul_le_mul_of_nonneg_right hz (by norm_num [r])) le_rfl)
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc hg) hd0) le_rfl) le_rfl

#print axioms score_affine
#print axioms mono_cap
end
end Stitch.Envelope

