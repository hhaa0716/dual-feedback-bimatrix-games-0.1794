import Tape.Base
import Tape.Defs

namespace Stitch.Tape
variable {X Y : Type} {E F : X → W} {m n : X → ℕ}

theorem Small.const (n : ℕ) : Small E (fun _ => n) :=
  ⟨Polynomial.C n,fun _ => by rw [Polynomial.eval_C]⟩

theorem Small.input (E : X → W) : Small E (fun x => (E x).length) :=
  ⟨Polynomial.X,fun _ => by rw [Polynomial.eval_X]⟩

theorem Small.add (a : Small E m) (b : Small E n) : Small E (fun x => m x + n x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p+q,fun x => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hp x) (hq x)⟩

theorem Small.mul (a : Small E m) (b : Small E n) : Small E (fun x => m x * n x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p*q,fun x => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp x) (hq x)⟩

theorem Small.up (a : Small E n) (h : ∀ x, m x ≤ n x) : Small E m := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p,fun x => (h x).trans (hp x)⟩

theorem Small.along (a : Small E n) (r : Y → X) :
    Small (fun y => E (r y)) (fun y => n (r y)) := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p,fun y => hp (r y)⟩

theorem Small.comp (a : Small E n) (b : P F E) : Small F n := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b.length
  exact ⟨p.comp q,fun x => by rw [Polynomial.eval_comp]; exact (hp x).trans (mono p (hq x))⟩

theorem U.bound (h : U E n) : Small E n := by
  simpa only [ones,List.length_replicate] using P.length h

section
variable {f g : X → ℕ}

theorem U.const (a : ℕ) : U E (fun _ => a) := P.const _

theorem U.along (h : U E f) (r : Y → X) :
    U (fun y => E (r y)) (fun y => f (r y)) := P.along h r

theorem U.comp (h : U E f) (b : P F E) : U F f := P.comp b h

theorem U.congr (h : U E f) (he : ∀ x, f x = g x) : U E g :=
  funext he ▸ h
end

section
variable {f g : X → ℕ}

theorem B.const (a : ℕ) : B E (fun _ => a) := P.const _

theorem B.along (h : B E f) (r : Y → X) :
    B (fun y => E (r y)) (fun y => f (r y)) := P.along h r

theorem B.comp (h : B E f) (b : P F E) : B F f := P.comp b h

theorem B.congr (h : B E f) (he : ∀ x, f x = g x) : B E g :=
  funext he ▸ h
end

section
variable {f g : X → Bool}

theorem BP.const (a : Bool) : BP E (fun _ => a) := P.const _

theorem BP.along (h : BP E f) (r : Y → X) :
    BP (fun y => E (r y)) (fun y => f (r y)) := P.along h r

theorem BP.comp (h : BP E f) (b : P F E) : BP F f := P.comp b h

theorem BP.congr (h : BP E f) (he : ∀ x, f x = g x) : BP E g :=
  funext he ▸ h
end

section
variable {f g : X → Prop}

theorem D.const (a : Prop) : D E (fun _ => a) := P.const _

theorem D.along (h : D E f) (r : Y → X) :
    D (fun y => E (r y)) (fun y => f (r y)) := P.along h r

theorem D.comp (h : D E f) (b : P F E) : D F f := P.comp b h

theorem D.congr (h : D E f) (he : ∀ x, f x ↔ g x) : D E g :=
  funext (fun x => propext (he x)) ▸ h
end

section
variable {f g : X → ℤ}

theorem Z.const (a : ℤ) : Z E (fun _ => a) := ⟨B.const _,D.const _⟩

theorem Z.along (h : Z E f) (r : Y → X) :
    Z (fun y => E (r y)) (fun y => f (r y)) := ⟨h.1.along r,h.2.along r⟩

theorem Z.comp (h : Z E f) (b : P F E) : Z F f := ⟨h.1.comp b,h.2.comp b⟩

theorem Z.congr (h : Z E f) (he : ∀ x, f x = g x) : Z E g :=
  funext he ▸ h
end

section
variable {f g : X → ℚ}

theorem Q.const (a : ℚ) : Q E (fun _ => a) := ⟨Z.const _,B.const _⟩

theorem Q.along (h : Q E f) (r : Y → X) :
    Q (fun y => E (r y)) (fun y => f (r y)) := ⟨h.1.along r,h.2.along r⟩

theorem Q.comp (h : Q E f) (b : P F E) : Q F f := ⟨h.1.comp b,h.2.comp b⟩

theorem Q.congr (h : Q E f) (he : ∀ x, f x = g x) : Q E g :=
  funext he ▸ h
end

end Stitch.Tape
