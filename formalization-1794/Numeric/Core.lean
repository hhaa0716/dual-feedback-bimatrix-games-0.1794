import Std

/-!
Integer version of the support function in certificate/static.md §4.
An integer in a given unit equals its real value times that unit.
There is no rounding in this module.
-/

namespace Stitch.IntCert

def Q : Int := 10000000
def D : Int := 100000000
def P : Int := 1000000000000
def K0 : Int := 3060 * D
def LAM : Int := 12 * K0
def UNIT : Int := P * LAM

/-- Objective or residual in units of UNIT. -/
structure V8 where
  xj : Int
  yj : Int
  xj' : Int
  yj' : Int
  xd : Int
  yd : Int
  xd' : Int
  yd' : Int

/-- The six affine inequalities, with data in units of P. -/
structure Rows where
  B : Int
  Z : Int
  bp : Int
  zp : Int
  cap : Int

/-- The six multipliers in units of LAM. -/
structure Dual where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
  l4 : Int
  l5 : Int

def boxRows (b₀ b₁ z₀ z₁ : Int) : Rows :=
  ⟨82060*b₁ + 17940*b₀, 82060*z₁ + 17940*z₀,
   82060*b₁ - 17940*Q, 82060*z₁ - 17940*Q, 2*P - 2180000*(P/Q)⟩

def validDual (l : Dual) : Bool :=
  decide (0 ≤ l.l0 ∧ l.l0 ≤ 10*LAM ∧
          0 ≤ l.l1 ∧ l.l1 ≤ 10*LAM ∧
          0 ≤ l.l2 ∧ l.l2 ≤ 10*LAM ∧
          0 ≤ l.l3 ∧ l.l3 ≤ 10*LAM ∧
          0 ≤ l.l4 ∧ l.l4 ≤ 10*LAM ∧
          0 ≤ l.l5 ∧ l.l5 ≤ 10*LAM ∧
          (l.l0 + l.l1)*3060 ≤ 1000*LAM*115)

def residual (s : Rows) (l : Dual) (c : V8) : V8 :=
  ⟨c.xj - (l.l0*P + l.l2*s.Z),
   c.yj - (l.l0*s.B + l.l2*P),
   c.xj' + (l.l0 - l.l4)*P - l.l3*s.Z,
   c.yj' - (l.l3 + l.l4)*P,
   c.xd - l.l1*P,
   c.yd + l.l2*P - l.l1*s.B,
   c.xd' + (l.l1 - l.l5)*P,
   c.yd' + (l.l3 - l.l5)*P⟩

def positiveSum (c : V8) : Int :=
  max 0 c.xj + max 0 c.yj + max 0 c.xj' + max 0 c.yj' +
  max 0 c.xd + max 0 c.yd + max 0 c.xd' + max 0 c.yd'

def rhs (s : Rows) (l : Dual) : Int :=
  (l.l0 + l.l1)*s.bp + (l.l2 + l.l3)*s.zp + (l.l4 + l.l5)*s.cap

def bound (s : Rows) (l : Dual) (c : V8) : Int :=
  rhs s l + positiveSum (residual s l c)

end Stitch.IntCert
