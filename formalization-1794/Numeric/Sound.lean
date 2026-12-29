import Numeric.Decode

/-!
Logical consequences of successful pure numerical checks.
The statements below do not assert that a large computed result has been
reduced by the kernel.
-/
namespace Stitch.IntCert

open Stitch.Cover (Box leaves Leaf)

private theorem guard_then {α : Type} {p : Prop} [Decidable p] {x : Option α} {a : α} :
    (do guard p; x) = some a ↔ p ∧ x = some a := by
  by_cases hp : p
  · simp [hp, guard]
  · simp [hp, guard]
    exact fun h => nomatch h

private theorem mapM_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) :
    ∃ y, f x = some y ∧ y ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    rcases Option.bind_eq_some_iff.mp ok with ⟨b, hb, rest⟩
    rcases Option.bind_eq_some_iff.mp rest with ⟨bs, hbs, he⟩
    change some (b :: bs) = some ys at he
    cases Option.some.inj he
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨b, h ▸ hb, List.mem_cons_self⟩
    · obtain ⟨y, hy, hym⟩ := ih hbs h
      exact ⟨y, hy, List.mem_cons_of_mem _ hym⟩

theorem control_mem {u : Box} (c : Clip) (hc : active u c = true)
    (i j : Nat) (hi : i < 4) (hj : j < 3) :
    ⟨c,i,j⟩ ∈ controls u := by
  have hm : c ∈ [Clip.affine,.low,.high] := by cases c <;> simp
  have him : i ∈ [0,3,1,2] := by simp; omega
  have hjm : j ∈ [0,2,1] := by simp; omega
  exact List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hm,hc⟩,
    List.mem_flatMap.mpr ⟨i, him, List.mem_map.mpr ⟨j,hjm,rfl⟩⟩⟩

theorem checkLeaf_valid {u g dual vs} (ok : checkLeaf u g dual = some vs) :
    validBox u = true ∧ validMass g = true := by
  simp only [checkLeaf, guard_then, Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1, ok.1.2⟩

/-- Every required slope index has a full control check using the *same*
mass vector. The specific multipliers may depend on the slope index. -/
theorem checkLeaf_control {u g dual vs} (ok : checkLeaf u g dual = some vs)
    (c : Clip) (hc : active u c = true) (i j : Nat) (hi : i < 4) (hj : j < 3) :
    ∃ (p : Param) (l : Nat → Dual) (v : Int),
      blossom u ⟨c,i,j⟩ = some p ∧
      calcControl p (rows u) u.z1 (dMass g)
        ((kernel g).zipIdx.map fun ((j,d),t) => (j,d,l t)) = some v ∧
      (⟨c,i,j⟩,v) ∈ vs := by
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp (control_mem c hc i j hi hj)
  simp only [checkLeaf, guard_then] at ok
  rcases Option.bind_eq_some_iff.mp ok.2.2 with ⟨vs', hm, hv⟩
  simp only [guard_then, Option.pure_def, Option.some.injEq] at hv
  cases hv.2
  obtain ⟨y, hy, hym⟩ := mapM_mem hm (List.mk_mem_zipIdx_iff_getElem?.mpr hr)
  rcases Option.bind_eq_some_iff.mp hy with ⟨p, hp, rest⟩
  rcases Option.bind_eq_some_iff.mp rest with ⟨v, hv, he⟩
  cases Option.some.inj he
  exact ⟨p, dual r, v, hp, hv, hym⟩

theorem checkFrame_spec {u d vs} (ok : checkFrame u d = some vs) :
    d.size = 6 * wordCount u ∧
    (List.range 6).map (word d) = endpoints u ∧
    checkLeaf u (readMass d) (readDual d) = some vs := by
  simpa only [checkFrame, guard_then, beq_iff_eq] using ok



/-- One packet per box, in order, with no missing or trailing packets.
Packets are frame payloads after the two-byte length prefix is removed. -/
def verifyList : List Box → List ByteArray → Bool
  | [], [] => true
  | u :: us, d :: ds => (checkFrame u d).isSome && verifyList us ds
  | _, _ => false

/-- The caller can independently certify a partition into smaller lists. -/
theorem verifyList_append {us vs ds es}
    (left : verifyList us ds = true) (right : verifyList vs es = true) :
    verifyList (us ++ vs) (ds ++ es) = true := by
  induction us generalizing ds with
  | nil =>
    cases ds with
    | nil => exact right
    | cons => contradiction
  | cons u us ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      rw [verifyList, Bool.and_eq_true] at left
      rw [List.cons_append, List.cons_append, verifyList, Bool.and_eq_true]
      exact ⟨left.1, ih left.2⟩

theorem verifyList_mem {us ds} (ok : verifyList us ds = true)
    {u : Box} (hu : u ∈ us) :
    ∃ d ∈ ds, ∃ vs, checkFrame u d = some vs := by
  induction us generalizing ds with
  | nil => simp at hu
  | cons b us ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      rw [verifyList, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hu with h | h
      · subst u
        exact ⟨d, List.mem_cons_self, Option.isSome_iff_exists.mp ok.1⟩
      · obtain ⟨d', hm, vs, hv⟩ := ih ok.2 h
        exact ⟨d', List.mem_cons_of_mem _ hm, vs, hv⟩

def verifyChunks (parts : List (List ByteArray)) : Bool :=
  verifyList leaves parts.flatten

/-- A mathematical premise on every leaf of the specific covering tree. -/
def VerifiedCover : Prop :=
  ∀ u, Leaf u → ∃ d vs, checkFrame u d = some vs

theorem verifiedCover_of_chunks {parts} (ok : verifyChunks parts = true) : VerifiedCover := by
  intro u hu
  obtain ⟨d, _, vs, hv⟩ := verifyList_mem (us := leaves) (ds := parts.flatten) ok hu
  exact ⟨d, vs, hv⟩

theorem VerifiedCover.leaf (ok : VerifiedCover) {u} (hu : Leaf u) :
    ∃ g dual vs, checkLeaf u g dual = some vs := by
  obtain ⟨d, vs, hd⟩ := ok u hu
  exact ⟨readMass d, readDual d, vs, (checkFrame_spec hd).2.2⟩

#print axioms verifiedCover_of_chunks
#print axioms VerifiedCover.leaf
#print axioms checkLeaf_control
#print axioms checkFrame_spec

end Stitch.IntCert
