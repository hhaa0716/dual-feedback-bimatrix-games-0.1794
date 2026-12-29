import Stitch.Application
import Stitch.Brouwer

/-!
# The nested triangular mesh

An atlas consists of finite original, first-level and second-level
vertex sets, a finite family of nested triangles and barycentric
incidence data. The geometric hypotheses are local mesh bounds, shared
vertex coordinates, coverage of the square and agreement of barycentric
coordinates on overlaps. We derive continuity by a finite closed-set
argument and obtain the game-independent fixed-point condition.
-/
noncomputable section
namespace Stitch.Charts

open Interpolation Application Prediction

abbrev Plane := ℝ × ℝ
def domain := Set.Icc Game.q Game.L ×ˢ Set.Icc Game.q Game.L

/-- Affine interpolation on a triangle, extended to ambient coordinates. -/
def aff (f : Fin 3 → Plane) (u : Fin 3 → ℝ) : Plane :=
  (∑ i, u i * (f i).1, ∑ i, u i * (f i).2)

theorem continuous_aff (f : Fin 3 → Plane) : Continuous (aff f) := by
  unfold aff
  fun_prop

variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]

/-- The three successive vertex triples of one triangle. -/
structure Piece (L V W : Type) where
  label : Fin 3 → L
  first : Fin 3 → V
  second : Fin 3 → W
  cv : Fin 3 → Prob (Fin 3)
  cw : Fin 3 → Prob (Fin 3)

/-- Original coordinates of each second-level vertex. -/
def Piece.corners (c : Piece L V W) (vertex : L → Label) (k : Fin 3) : Plane :=
  let loc (i : Fin 2) := mean (c.cw k) fun j =>
    mean (c.cv j) fun u => vertex (c.label u) i
  (loc 0, loc 1)

/-- The atlas has no game, payoff, slope or fixed-point data. -/
structure Atlas (L V W C : Type) [Fintype L] [Fintype V] [Fintype W]
    (vertex : L → Label) (Δ : ℝ) where
  toBase : V → Prob L
  toFirst : W → Prob V
  piece : C → Piece L V W
  first : ∀ c k, toBase ((piece c).first k) = push ((piece c).cv k) (piece c).label
  second : ∀ c k, toFirst ((piece c).second k) = push ((piece c).cw k) (piece c).first
  diameter : ∀ c k k' i,
    |vertex ((piece c).label k) i - vertex ((piece c).label k') i| ≤ Δ
  grid₁ : ∀ c, GridCell (1 / 10^18) (piece c).cv
  grid₂ : ∀ c, GridCell (1 / 10^18) (piece c).cw
  cover : ∀ x ∈ domain, ∃ c, ∃ l : Prob (Fin 3), aff ((piece c).corners vertex) l.w = x
  overlap : ∀ c d (l m : Prob (Fin 3)),
    aff ((piece c).corners vertex) l.w = aff ((piece d).corners vertex) m.w →
    push l (piece c).second = push m (piece d).second

namespace Atlas
variable {vertex : L → Label} {Δ : ℝ} (G : Atlas L V W C vertex Δ)

omit [Fintype C] in
/-- A scalar at each global second-level vertex determines the same
value on both sides of any common edge. -/
theorem shared (f : W → ℝ) (c d : C) (l m : Prob (Fin 3))
    (h : aff ((G.piece c).corners vertex) l.w = aff ((G.piece d).corners vertex) m.w) :
    mean l (fun k => f ((G.piece c).second k)) =
    mean m (fun k => f ((G.piece d).second k)) := by
  rw [← push_mean l (G.piece c).second f, ← push_mean m (G.piece d).second f,
    G.overlap c d l m h]

/-- The affine pieces glue. A preimage of a closed set is, relative to
the square, a finite union of continuous images of compact subsets of
the standard simplex. This also works on degenerate triangles. -/
theorem glue (f : W → Plane) :
    ∃ F : Plane → Plane, ContinuousOn F domain ∧
      ∀ c (l : Prob (Fin 3)), aff ((G.piece c).corners vertex) l.w ∈ domain →
        F (aff ((G.piece c).corners vertex) l.w) =
          aff (fun k => f ((G.piece c).second k)) l.w := by
  classical
  let pos (c : C) := aff ((G.piece c).corners vertex)
  let val (c : C) := aff (fun k => f ((G.piece c).second k))
  have localValue (x : Plane) (hx : x ∈ domain) :
      ∃ y, ∀ c (l : Prob (Fin 3)), pos c l.w = x → y = val c l.w := by
    obtain ⟨d,m,hd⟩ := G.cover x hx
    refine ⟨val d m.w, fun c l hl => ?_⟩
    have he : pos d m.w = pos c l.w := hd.trans hl.symm
    exact Prod.ext (G.shared (fun w => (f w).1) d c m l he)
      (G.shared (fun w => (f w).2) d c m l he)
  let F (x : Plane) := if h : x ∈ domain then (localValue x h).choose else (0,0)
  have eq (c : C) (l : Prob (Fin 3)) (h : pos c l.w ∈ domain) :
      F (pos c l.w) = val c l.w := by
    unfold F
    rw [dif_pos h]
    exact (localValue _ h).choose_spec c l rfl
  refine ⟨F, ?_, eq⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  let cell (c : C) := stdSimplex ℝ (Fin 3) ∩ val c ⁻¹' t
  have closed (c : C) : IsClosed (pos c '' cell c) := by
    have hc : IsCompact (cell c) := (isCompact_stdSimplex ℝ (Fin 3)).inter_right
      (ht.preimage (continuous_aff _))
    exact (hc.image (continuous_aff _)).isClosed
  refine ⟨⋃ c, pos c '' cell c, isClosed_iUnion_of_finite closed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx,hD⟩
    obtain ⟨c,l,rfl⟩ := G.cover x hD
    refine ⟨Set.mem_iUnion.mpr ⟨c,l.w,⟨⟨l.nonneg,l.mass⟩,?_⟩,rfl⟩,hD⟩
    exact Set.mem_preimage.mpr ((eq c l hD) ▸ (show F (pos c l.w) ∈ t from hx))
  · rintro ⟨hx,hD⟩
    obtain ⟨c,u,⟨hu,ht'⟩,rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨Set.mem_preimage.mpr ?_,hD⟩
    rw [eq c ⟨u,hu.1,hu.2⟩ hD]
    exact ht'

end Atlas

variable {I J : Type} [Fintype I] [Fintype J]

theorem push_mix (l : Prob (Fin 3)) (idx : Fin 3 → L) (p : L → Prob I) :
    mix (push l idx) p = mix l (fun k => p (idx k)) := by
  have ext_weights {a b : Prob I} (h : a.w = b.w) : a = b := by
    cases a; cases b; congr
  apply ext_weights
  funext i
  exact push_mean l idx (fun j => (p j).w i)

namespace Atlas
variable {vertex : L → Label} {Δ : ℝ} (G : Atlas L V W C vertex Δ)
    (p : L → Prob I) (oracle : Prob I → Game.Dist (I × Bool))

/-- One LP record per global first-level vertex. -/
def reply₁ (v : V) := oracle (mix (G.toBase v) p)

def row₁ (v : V) := prob (Game.normalize (G.reply₁ p oracle v))

/-- One LP record per global second-level vertex. -/
def reply₂ (w : W) := oracle (mix (G.toFirst w) (G.row₁ p oracle))

def values (w : W) : Plane :=
  (mean (G.toFirst w) (fun v => Game.slope (G.reply₁ p oracle v)),
   Game.slope (G.reply₂ p oracle w))

def record (c : C) (l : Prob (Fin 3)) : Round L I where
  label := (G.piece c).label
  cv := (G.piece c).cv
  cw := (G.piece c).cw
  l₂ := l
  π₁ k := G.reply₁ p oracle ((G.piece c).first k)
  π₂ k := G.reply₂ p oracle ((G.piece c).second k)

omit [Fintype C] in
theorem follows (c : C) (l : Prob (Fin 3)) :
    Follows oracle p (G.record p oracle c l) := by
  constructor
  · intro k
    change oracle (mix (G.toBase ((G.piece c).first k)) p) = _
    rw [G.first, push_mix]
    rfl
  · intro k
    change oracle (mix (G.toFirst ((G.piece c).second k)) (G.row₁ p oracle)) = _
    rw [G.second, push_mix]
    rfl

omit [Fintype C] in
theorem position (c : C) (l : Prob (Fin 3)) :
    let r := G.record p oracle c l
    aff ((G.piece c).corners vertex) l.w = (r.x vertex 0, r.x vertex 1) := by
  dsimp only
  simp only [Round.x, Round.l₀, Round.l₁, mean_mix]
  rfl

omit [Fintype C] in
theorem evaluation (c : C) (l : Prob (Fin 3)) :
    let r := G.record p oracle c l
    aff (fun k => G.values p oracle ((G.piece c).second k)) l.w =
      (mean r.l₁ r.a, mean r.l₂ r.b) := by
  dsimp only
  rw [Round.l₁, mean_mix]
  refine Prod.ext ?_ rfl
  change mean l (fun k => mean (G.toFirst ((G.piece c).second k))
    (fun v => Game.slope (G.reply₁ p oracle v))) =
      mean l (fun k => mean ((G.piece c).cw k) (fun j =>
        Game.slope (G.reply₁ p oracle ((G.piece c).first j))))
  apply congrArg (mean l)
  funext k
  rw [G.second, push_mean]

omit [Fintype C] in
theorem value_mem (w : W) : G.values p oracle w ∈ domain :=
  ⟨mean_bounds (G.toFirst w) (fun v => Game.slope_range (G.reply₁ p oracle v)),
    Game.slope_range (G.reply₂ p oracle w)⟩

end Atlas

/-- Any such geometric atlas supplies the fixed-point requirement of
the online construction. Continuity and the self-map property have
both been derived for the actual pair of interpolated slopes. -/
theorem Atlas.fixedPoint {vertex : L → Label} {Δ : ℝ} (G : Atlas L V W C vertex Δ) :
    Application.FixedPoint vertex Δ := by
  intro I inst p oracle
  obtain ⟨F,hF,hpiece⟩ := G.glue (G.values p oracle)
  have hm : Set.MapsTo F domain domain := by
    intro x hx
    obtain ⟨c,l,rfl⟩ := G.cover x hx
    rw [hpiece c l hx]
    exact ⟨mean_bounds l (f := fun k => (G.values p oracle ((G.piece c).second k)).1)
        (fun k => (G.value_mem p oracle ((G.piece c).second k)).1),
      mean_bounds l (f := fun k => (G.values p oracle ((G.piece c).second k)).2)
        (fun k => (G.value_mem p oracle ((G.piece c).second k)).2)⟩
  have hq : Game.q ≤ Game.L := by norm_num [Game.q, Game.L, Game.R, Game.r]
  obtain ⟨x,hx,hfix⟩ := Brouwer.square hq hF hm
  obtain ⟨c,l,rfl⟩ := G.cover x hx
  rw [hpiece c l hx, G.evaluation p oracle c l, G.position p oracle c l] at hfix
  refine ⟨G.record p oracle c l, ?_, G.follows p oracle c l⟩
  exact ⟨G.diameter c, G.grid₁ c, G.grid₂ c, congrArg Prod.fst hfix, congrArg Prod.snd hfix⟩

/-- The conclusion on a bimatrix game, with only the static certificate
and the ordinary geometric mesh data left as inputs. -/
theorem game_1794 (cert : Endgame.StaticHyp Endgame.windows)
    {vertex : L → Label} {Δ : ℝ} (hΔ : Mesh Δ) (G : Atlas L V W C vertex Δ)
    [Nonempty I] [Nonempty J] {A B : I → J → ℝ} (hA : Game.Box A) (hB : Game.Box B) :
    ∃ p y, Game.Nash A B p y :=
  Application.game_1794 cert hΔ G.fixedPoint hA hB

#print axioms Atlas.glue
#print axioms Atlas.fixedPoint
#print axioms game_1794

end Stitch.Charts
end
