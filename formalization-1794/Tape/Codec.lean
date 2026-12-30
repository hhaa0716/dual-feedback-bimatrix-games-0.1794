import Tape.Iter
import Tape.Array

namespace Stitch.Tape
noncomputable def zcode (i : ℤ) := pair i.natAbs.bits [truth (i<0)]
noncomputable def qcode (a : ℚ) := pair (zcode a.num) a.den.bits

variable {X : Type} {E : X → W} {n : X → ℕ}

section
variable {i : X → ℤ} {a : ∀ x, Fin (n x) → ℤ}

theorem Z.code (h : Z E i) : P E (fun x => zcode (i x)) :=
  P.fork h.1 h.2

theorem Z.of_code (h : P E (fun x => zcode (i x))) : Z E i :=
  ⟨P.fst (g := fun x => [truth (i x < 0)]) h,P.snd (f := fun x => (i x).natAbs.bits) h⟩

theorem ZA.code (h : ZA E n a) : Arr E n (fun x j => zcode (a x j)) :=
  Z.code h

theorem ZA.of_code (h : Arr E n (fun x j => zcode (a x j))) : ZA E n a :=
  Z.of_code h
end

section
variable {i : X → ℚ} {a : ∀ x, Fin (n x) → ℚ}

theorem Q.code (h : Q E i) : P E (fun x => qcode (i x)) :=
  P.fork (Z.code h.1) h.2

theorem Q.of_code (h : P E (fun x => qcode (i x))) : Q E i :=
  ⟨Z.of_code (P.fst (g := fun x => (i x).den.bits) h),P.snd (f := fun x => zcode (i x).num) h⟩

theorem QA.code (h : QA E n a) : Arr E n (fun x j => qcode (a x j)) :=
  Q.code h

theorem QA.of_code (h : Arr E n (fun x j => qcode (a x j))) : QA E n a :=
  Q.of_code h
end

end Stitch.Tape
