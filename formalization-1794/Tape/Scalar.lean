import Tape.Tag
import Tape.Rat
import Tape.IO

namespace Stitch.Tape
open Fixed Stitch.Uniform

theorem atom_ok (d : ℕ) : Tagged d .atom := by
  intro X E x c t ha hp _ ht
  have hc : ∀ z, ∃ i, c z = .atom i := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h ⊢
  choose i hi using hc
  have h : P E (fun z => Code.unary (i z) ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [hi]; rfl
  obtain ⟨hu,hr⟩ := h.unary
  exact ⟨(Q.atom (x := x) ha hu).congr fun z => by rw [hi,Code.eval]; rfl,hr⟩

theorem lit_ok (d : ℕ) : Tagged d .lit := by
  intro X E x c t _ hp _ ht
  have hc : ∀ z, ∃ i, c z = .lit i := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h ⊢
  choose i hi using hc
  have h : P E (fun z => Code.fraction (i z) ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [hi]; rfl
  obtain ⟨hu,hr⟩ := Q.literal (q := i) h
  exact ⟨hu.congr fun z => by rw [hi,Code.eval],hr⟩

private theorem zero_other (k : Tag) (a : k ≠ .atom) (b : k ≠ .lit) : Tagged 0 k := by
  intro X E x c t _ _ h ht
  have he (z : X) : False := by
    have g := h z
    have e := ht z
    cases hc : c z <;> rw [hc] at e g <;> simp [Shallow,tag] at g e <;> grind
  exact ⟨(Q.const 0).congr (fun z => (he z).elim),(P.const []).congr (fun z => (he z).elim)⟩

theorem zero_ok : Reads 0 := by
  apply read_by_tags
  intro k
  by_cases a : k = .atom
  · subst k; exact atom_ok _
  by_cases b : k = .lit
  · subst k; exact lit_ok _
  exact zero_other k a b

variable {d : ℕ}

theorem add_ok (ih : Reads d) : Tagged (d+1) .add := by
  intro X E x c t ha hp hd ht
  have hc : ∀ z, ∃ a b, c z = .add a b := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h ⊢
  choose a b he using hc
  have h : P E (fun z => (a z).encode ++ (b z).encode ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [he]; rfl
  simp only [List.append_assoc] at h
  have hdepth (z : X) := hd z
  simp only [he,Shallow] at hdepth
  obtain ⟨qa,h0⟩ := ih (x := x) (c := a) ha h (fun z => (hdepth z).1)
  obtain ⟨qb,h1⟩ := ih (x := x) (c := b) ha h0 (fun z => (hdepth z).2)
  exact ⟨(qa.add qb).congr fun z => by rw [he,Code.eval],h1⟩

theorem sub_ok (ih : Reads d) : Tagged (d+1) .sub := by
  intro X E x c t ha hp hd ht
  have hc : ∀ z, ∃ a b, c z = .sub a b := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h ⊢
  choose a b he using hc
  have h : P E (fun z => (a z).encode ++ (b z).encode ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [he]; rfl
  simp only [List.append_assoc] at h
  have hdepth (z : X) := hd z
  simp only [he,Shallow] at hdepth
  obtain ⟨qa,h0⟩ := ih (x := x) (c := a) ha h (fun z => (hdepth z).1)
  obtain ⟨qb,h1⟩ := ih (x := x) (c := b) ha h0 (fun z => (hdepth z).2)
  exact ⟨(qa.sub qb).congr fun z => by rw [he,Code.eval],h1⟩

theorem mul_ok (ih : Reads d) : Tagged (d+1) .mul := by
  intro X E x c t ha hp hd ht
  have hc : ∀ z, ∃ a b, c z = .mul a b := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h ⊢
  choose a b he using hc
  have h : P E (fun z => (a z).encode ++ (b z).encode ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [he]; rfl
  simp only [List.append_assoc] at h
  have hdepth (z : X) := hd z
  simp only [he,Shallow] at hdepth
  obtain ⟨qa,h0⟩ := ih (x := x) (c := a) ha h (fun z => (hdepth z).1)
  obtain ⟨qb,h1⟩ := ih (x := x) (c := b) ha h0 (fun z => (hdepth z).2)
  exact ⟨(qa.mul qb).congr fun z => by rw [he,Code.eval],h1⟩

theorem div_ok (ih : Reads d) : Tagged (d+1) .div := by
  intro X E x c t ha hp hd ht
  have hc : ∀ z, ∃ a b, c z = .div a b := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h ⊢
  choose a b he using hc
  have h : P E (fun z => (a z).encode ++ (b z).encode ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [he]; rfl
  simp only [List.append_assoc] at h
  have hdepth (z : X) := hd z
  simp only [he,Shallow] at hdepth
  obtain ⟨qa,h0⟩ := ih (x := x) (c := a) ha h (fun z => (hdepth z).1)
  obtain ⟨qb,h1⟩ := ih (x := x) (c := b) ha h0 (fun z => (hdepth z).2)
  exact ⟨(qa.div qb).congr fun z => by rw [he,Code.eval],h1⟩

theorem branch_ok (ih : Reads d) : Tagged (d+1) .branch := by
  intro X E x c t ha hp hd ht
  have hc : ∀ z, ∃ a b u v, c z = .branch a b u v := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h ⊢
  choose a b u v he using hc
  have h : P E (fun z => (a z).encode ++ (b z).encode ++ (u z).encode ++ (v z).encode ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [he]; rfl
  simp only [List.append_assoc] at h
  have hdepth (z : X) := hd z
  simp only [he,Shallow] at hdepth
  obtain ⟨qa,h0⟩ := ih (x := x) (c := a) ha h (fun z => (hdepth z).1)
  obtain ⟨qb,h1⟩ := ih (x := x) (c := b) ha h0 (fun z => (hdepth z).2.1)
  obtain ⟨qu,h2⟩ := ih (x := x) (c := u) ha h1 (fun z => (hdepth z).2.2.1)
  obtain ⟨qv,h3⟩ := ih (x := x) (c := v) ha h2 (fun z => (hdepth z).2.2.2)
  exact ⟨(Q.ite (qa.le qb) qu qv).congr fun z => by rw [he,Code.eval],h3⟩

end Stitch.Tape
