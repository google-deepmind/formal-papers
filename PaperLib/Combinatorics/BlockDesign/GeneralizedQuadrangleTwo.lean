module

public import PaperLib.Combinatorics.BlockDesign.DesignCode
public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import PaperLib.Combinatorics.BlockDesign.SymplecticQuadrangle
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangleParameters
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.LinearCombination

/-!
# The Unique Generalized Quadrangle of Order `(2, 2)`: `Q(4, 2)`, Grids, and Uniqueness

The parabolic quadric $Q(4, 2) \subseteq \mathrm{PG}(4, 2)$, its canonical isomorphism with the
symplectic generalized quadrangle $W(2)$, the characterization of $3 \times 3$ grids in $Q(4, 2)$
as hyperbolic hyperplane sections $Q^+(3, 2)$, structural properties of $3 \times 3$ grids and
their external chambers in arbitrary $\mathrm{GQ}(2, 2)$, and the Payne–Thas uniqueness theorem
showing that every $\mathrm{GQ}(2, 2)$ is isomorphic to $W(2)$ and to $Q(4, 2)$. All results are
proved under standard Lean axioms.

## Main declarations

- `BlockIncidence.Iso.collinear_iff`, `BlockIncidence.Iso.isGeneralizedQuadrangle`,
  `BlockIncidence.Iso.isOvoid_map_iff`, `BlockIncidence.Iso.isSpread_map_iff`,
  `BlockIncidence.Iso.isThreeByThreeGrid_map_iff`: transport of collinearity, generalized quadrangle
  structure, ovoids, spreads, and $3 \times 3$ grids along `BlockIncidence.Iso`.
- `BlockIncidence.parabolicQ42Form`, `BlockIncidence.parabolicQ42QuadraticForm`,
  `BlockIncidence.IsOnParabolicQ42`, `BlockIncidence.ParabolicQ42Point`,
  `BlockIncidence.parabolicQ42PointEquivProj`, `BlockIncidence.ParabolicQ42Line`,
  `BlockIncidence.parabolicQ42Lines`, `BlockIncidence.parabolicQ42IsoSymplecticW2`,
  `BlockIncidence.instIsGeneralizedQuadrangleParabolicQ42`: the parabolic quadric $Q(4, 2)$ in
  $\mathrm{PG}(4, 2)$ and its canonical isomorphism with $W(2)$.
- `BlockIncidence.IsThreeByThreeGrid`, `BlockIncidence.IsHyperbolicSectionQ42`,
  `BlockIncidence.isThreeByThreeGrid_parabolicQ42_iff_hyperbolicSection`,
  `BlockIncidence.exists_isThreeByThreeGrid_parabolicQ42`,
  `BlockIncidence.IsThreeByThreeGrid.existsUnique_external_line`,
  `BlockIncidence.IsThreeByThreeGrid.card_external_chambers_eq_nine`,
  `BlockIncidence.IsThreeByThreeGrid.external_chambers_non_opposite`,
  `BlockIncidence.IsThreeByThreeGrid.external_point_lines_meet_grid`: $3 \times 3$ grids,
  hyperbolic hyperplane sections $Q^+(3, 2) \subseteq Q(4, 2)$, external chambers, and external
  points.
- `IsGeneralizedQuadrangle.nonempty_iso_symplecticW2`,
  `IsGeneralizedQuadrangle.nonempty_iso_parabolicQ42`,
  `IsGeneralizedQuadrangle.nonempty_iso_of_two_two`,
  `IsGeneralizedQuadrangle.exists_isOvoid_of_two_two`,
  `IsGeneralizedQuadrangle.exists_isSpread_of_two_two`,
  `IsGeneralizedQuadrangle.exists_isThreeByThreeGrid_of_two_two`,
  `IsGeneralizedQuadrangle.nonempty_duality_of_two_two`: uniqueness of $\mathrm{GQ}(2, 2)$ and
  existence of ovoids, spreads, $3 \times 3$ grids, and self-dualities.

## References

* Klaus Metsch, *The chromatic number of a two families of generalized Kneser graphs related to
  finite generalized quadrangles and finite projective 3-spaces*, arXiv:2102.06688 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace BlockIncidence

open scoped LinearAlgebra.Projectivization

/-! ### Transport along `BlockIncidence.Iso` -/

section IsoTransport

variable {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}

/-- Collinearity is preserved and reflected by `BlockIncidence.Iso`. -/
lemma Iso.collinear_iff (e : Iso blocks₁ blocks₂) (x y : P₁) :
    Collinear blocks₂ (e.pointEquiv x) (e.pointEquiv y) ↔ Collinear blocks₁ x y :=
  ⟨fun ⟨l, hx, hy⟩ ↦ ⟨(Iso.blockEquiv e).symm l,
      by rw [← Iso.mem_blocks_iff e, Equiv.apply_symm_apply]; exact hx,
      by rw [← Iso.mem_blocks_iff e, Equiv.apply_symm_apply]; exact hy⟩,
   fun ⟨l, hx, hy⟩ ↦ ⟨Iso.blockEquiv e l, (Iso.mem_blocks_iff e x l).mpr hx,
      (Iso.mem_blocks_iff e y l).mpr hy⟩⟩

/-- Point-pencil cardinalities are preserved by `BlockIncidence.Iso`. -/
@[simp] lemma Iso.card_pointPencil_eq [Fintype B₁] [Fintype B₂]
    (e : Iso blocks₁ blocks₂) (x : P₁) :
    (pointPencil blocks₂ (e.pointEquiv x)).card = (pointPencil blocks₁ x).card := by
  let he : {l : B₁ // l ∈ pointPencil blocks₁ x} ≃
      {l : B₂ // l ∈ pointPencil blocks₂ (e.pointEquiv x)} :=
    ⟨fun l ↦ ⟨Iso.blockEquiv e l.val, by
        rw [mem_pointPencil, Iso.mem_blocks_iff]; exact (mem_pointPencil blocks₁).mp l.property⟩,
      fun l ↦ ⟨(Iso.blockEquiv e).symm l.val, by
        rw [mem_pointPencil, ← Iso.mem_blocks_iff e, Equiv.apply_symm_apply]
        exact (mem_pointPencil blocks₂).mp l.property⟩,
      fun l ↦ Subtype.ext ((Iso.blockEquiv e).symm_apply_apply l.val),
      fun l ↦ Subtype.ext ((Iso.blockEquiv e).apply_symm_apply l.val)⟩
  simpa [Fintype.card_coe] using (Fintype.card_congr he).symm

/-- Block cardinalities are preserved by `BlockIncidence.Iso`. -/
@[simp] lemma Iso.card_blocks_eq (e : Iso blocks₁ blocks₂) (b : B₁) :
    (blocks₂ (Iso.blockEquiv e b)).card = (blocks₁ b).card := by
  let he : {x : P₁ // x ∈ blocks₁ b} ≃ {y : P₂ // y ∈ blocks₂ (Iso.blockEquiv e b)} :=
    ⟨fun x ↦ ⟨e.pointEquiv x.val, (Iso.mem_blocks_iff e x.val b).mpr x.property⟩,
      fun y ↦ ⟨e.pointEquiv.symm y.val, (Iso.mem_blocks_symm_iff e y.val b).mpr y.property⟩,
      fun x ↦ Subtype.ext (e.pointEquiv.symm_apply_apply x.val),
      fun y ↦ Subtype.ext (e.pointEquiv.apply_symm_apply y.val)⟩
  simpa [Fintype.card_coe] using (Fintype.card_congr he).symm

/-- Transport `IsGeneralizedQuadrangle` forward along `BlockIncidence.Iso`. -/
theorem Iso.isGeneralizedQuadrangle [Fintype B₁] [Fintype B₂] {s t : ℕ}
    (e : Iso blocks₁ blocks₂) [hQ : IsGeneralizedQuadrangle blocks₁ s t] :
    IsGeneralizedQuadrangle blocks₂ s t where
  lines_nonempty := let ⟨l, _⟩ := hQ.lines_nonempty; ⟨Iso.blockEquiv e l, Finset.mem_univ _⟩
  card_lines l := by
    have h := Iso.card_blocks_eq e ((Iso.blockEquiv e).symm l)
    rw [Equiv.apply_symm_apply] at h; exact h.trans (hQ.card_lines _)
  card_pointPencil x := by
    have h := Iso.card_pointPencil_eq e (e.pointEquiv.symm x)
    rw [Equiv.apply_symm_apply] at h; exact h.trans (hQ.card_pointPencil _)
  inter_lines_subsingleton l₁ l₂ hne x hx y hy := by
    have hne' : (Iso.blockEquiv e).symm l₁ ≠ (Iso.blockEquiv e).symm l₂ :=
      fun h ↦ hne ((Iso.blockEquiv e).symm.injective h)
    have hmem : ∀ (u : P₂) (l : B₂), u ∈ blocks₂ l →
        e.pointEquiv.symm u ∈ blocks₁ ((Iso.blockEquiv e).symm l) := fun u l hu ↦ by
      rw [Iso.mem_blocks_symm_iff, Equiv.apply_symm_apply]; exact hu
    exact e.pointEquiv.symm.injective
      (hQ.inter_lines_subsingleton hne' ⟨hmem x l₁ hx.1, hmem x l₂ hx.2⟩
        ⟨hmem y l₁ hy.1, hmem y l₂ hy.2⟩)
  existsUnique_collinear_on_line x l hx := by
    have hx' : e.pointEquiv.symm x ∉ blocks₁ ((Iso.blockEquiv e).symm l) := fun h ↦
      hx (by simpa [Iso.mem_blocks_symm_iff] using h)
    obtain ⟨y, ⟨hy_mem, hy_col⟩, hy_uniq⟩ :=
      hQ.existsUnique_collinear_on_line (e.pointEquiv.symm x) ((Iso.blockEquiv e).symm l) hx'
    refine ⟨e.pointEquiv y, ⟨?_, ?_⟩, fun z ⟨hz_mem, hz_col⟩ ↦ ?_⟩
    · have h := (Iso.mem_blocks_iff e y ((Iso.blockEquiv e).symm l)).mpr hy_mem
      rwa [Equiv.apply_symm_apply] at h
    · simpa using (Iso.collinear_iff e (e.pointEquiv.symm x) y).mpr hy_col
    · have hz_eq : e.pointEquiv.symm z = y := hy_uniq (e.pointEquiv.symm z)
        ⟨by rw [Iso.mem_blocks_symm_iff, Equiv.apply_symm_apply]; exact hz_mem,
         (Iso.collinear_iff e (e.pointEquiv.symm x) (e.pointEquiv.symm z)).mp
           (by simpa using hz_col)⟩
      simpa using congrArg e.pointEquiv hz_eq

/-- Ovoids transport cleanly along `BlockIncidence.Iso`. -/
theorem Iso.isOvoid_map_iff (e : Iso blocks₁ blocks₂) (O : Finset P₁) :
    IsOvoid blocks₂ (O.map e.pointEquiv.toEmbedding) ↔ IsOvoid blocks₁ O := by
  simp only [isOvoid_iff]
  refine ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩
  · obtain ⟨y, ⟨hyO, hyl⟩, hyu⟩ := h (Iso.blockEquiv e l)
    obtain ⟨x, hxO, rfl⟩ := Finset.mem_map.mp hyO
    refine ⟨x, ⟨hxO, (Iso.mem_blocks_iff e x l).mp hyl⟩, fun x' ⟨hx'O, hx'l⟩ ↦
      e.pointEquiv.injective (hyu (e.pointEquiv x')
        ⟨Finset.mem_map_of_mem _ hx'O, (Iso.mem_blocks_iff e x' l).mpr hx'l⟩)⟩
  · obtain ⟨x, ⟨hxO, hxl⟩, hxu⟩ := h ((Iso.blockEquiv e).symm l)
    have hxl' : e.pointEquiv x ∈ blocks₂ l := by
      have h' := (Iso.mem_blocks_iff e x ((Iso.blockEquiv e).symm l)).mpr hxl
      rwa [Equiv.apply_symm_apply] at h'
    refine ⟨e.pointEquiv x, ⟨Finset.mem_map_of_mem _ hxO, hxl'⟩, fun y ⟨hyO, hyl⟩ ↦ ?_⟩
    obtain ⟨x', hx'O, rfl⟩ := Finset.mem_map.mp hyO
    refine congrArg e.pointEquiv (hxu x' ⟨hx'O, ?_⟩)
    rw [← Iso.mem_blocks_iff e, Equiv.apply_symm_apply]; exact hyl

/-- Spreads transport cleanly along `BlockIncidence.Iso`. -/
theorem Iso.isSpread_map_iff (e : Iso blocks₁ blocks₂) (S : Finset B₁) :
    IsSpread blocks₂ (S.map (Iso.blockEquiv e).toEmbedding) ↔ IsSpread blocks₁ S := by
  simp only [isSpread_iff]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨l, ⟨hlS, hxl⟩, hlu⟩ := h (e.pointEquiv x)
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_map.mp hlS
    refine ⟨b, ⟨hbS, (Iso.mem_blocks_iff e x b).mp hxl⟩, fun b' ⟨hb'S, hxb'⟩ ↦
      (Iso.blockEquiv e).injective (hlu (Iso.blockEquiv e b')
        ⟨Finset.mem_map_of_mem _ hb'S, (Iso.mem_blocks_iff e x b').mpr hxb'⟩)⟩
  · obtain ⟨b, ⟨hbS, hyb⟩, hbu⟩ := h (e.pointEquiv.symm y)
    refine ⟨Iso.blockEquiv e b, ⟨Finset.mem_map_of_mem _ hbS,
      (Iso.mem_blocks_symm_iff e y b).mp hyb⟩, fun l ⟨hlS, hyl⟩ ↦ ?_⟩
    obtain ⟨b', hb'S, rfl⟩ := Finset.mem_map.mp hlS
    exact congrArg (Iso.blockEquiv e) (hbu b' ⟨hb'S, (Iso.mem_blocks_symm_iff e y b').mpr hyl⟩)

end IsoTransport

/-! ### The parabolic quadric `Q(4, 2) ⊆ PG(4, 2)` and its isomorphism with `W(2)` -/

section ParabolicQ42

/-- Standard parabolic quadratic form `x₀x₁ + x₂x₃ + x₄²` on `Fin 5 → ZMod 2`. -/
def parabolicQ42Form (x : Fin 5 → ZMod 2) : ZMod 2 :=
  x 0 * x 1 + x 2 * x 3 + x 4 * x 4

/-- Definitional unfolding of `BlockIncidence.parabolicQ42Form`. -/
lemma parabolicQ42Form_def :
    parabolicQ42Form = fun x : Fin 5 → ZMod 2 ↦ x 0 * x 1 + x 2 * x 3 + x 4 * x 4 := by rfl

/-- Coordinate evaluation of `BlockIncidence.parabolicQ42Form`. -/
@[simp, grind =] lemma parabolicQ42Form_apply (x : Fin 5 → ZMod 2) :
    parabolicQ42Form x = x 0 * x 1 + x 2 * x 3 + x 4 * x 4 := by rfl

private def proj4Map : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x i := x i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Polar identity: the polar form of `parabolicQ42Form` pulls back `symplecticFormF2` along
coordinate projection onto the first four coordinates. -/
theorem parabolicQ42Form_add (x y : Fin 5 → ZMod 2) :
    parabolicQ42Form (x + y) = parabolicQ42Form x + parabolicQ42Form y +
      symplecticFormF2 (fun i : Fin 4 ↦ x i.castSucc) (fun i : Fin 4 ↦ y i.castSucc) := by
  simp only [parabolicQ42Form_apply, symplecticFormF2_apply, Pi.add_apply]
  have h4 : x 4 * y 4 + y 4 * x 4 = 0 := by
    rw [mul_comm (y 4) (x 4), CharTwo.add_self_eq_zero]
  change (x 0 + y 0) * (x 1 + y 1) + (x 2 + y 2) * (x 3 + y 3) + (x 4 + y 4) * (x 4 + y 4) =
    (x 0 * x 1 + x 2 * x 3 + x 4 * x 4) + (y 0 * y 1 + y 2 * y 3 + y 4 * y 4) +
      (x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2)
  linear_combination h4

/-- Bundled `QuadraticForm (ZMod 2) (Fin 5 → ZMod 2)` realizing `parabolicQ42Form`. -/
def parabolicQ42QuadraticForm : QuadraticForm (ZMod 2) (Fin 5 → ZMod 2) where
  toFun := parabolicQ42Form
  toFun_smul a x := by simp only [parabolicQ42Form_apply, Pi.smul_apply, smul_eq_mul]; ring
  exists_companion' :=
    ⟨LinearMap.mk₂ (ZMod 2) (fun x y ↦ x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2)
      (fun x y z ↦ by simp only [Pi.add_apply]; ring)
      (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun x y z ↦ by simp only [Pi.add_apply]; ring)
      (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring),
     fun x y ↦ by simpa [symplecticFormF2_apply] using parabolicQ42Form_add x y⟩

/-- Pointwise evaluation of `BlockIncidence.parabolicQ42QuadraticForm`. -/
@[simp, grind =] lemma parabolicQ42QuadraticForm_apply (x : Fin 5 → ZMod 2) :
    parabolicQ42QuadraticForm x = parabolicQ42Form x := by rfl

/-- Predicate asserting that a projective point `p ∈ PG(4, 2)` lies on `Q(4, 2)`. -/
def IsOnParabolicQ42 (p : ℙ (ZMod 2) (Fin 5 → ZMod 2)) : Prop :=
  parabolicQ42Form p.rep = 0

/-- Characterization of `BlockIncidence.IsOnParabolicQ42`. -/
@[simp, grind =] lemma isOnParabolicQ42_iff (p : ℙ (ZMod 2) (Fin 5 → ZMod 2)) :
    IsOnParabolicQ42 p ↔ parabolicQ42Form p.rep = 0 := by rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by revert a; decide

private lemma zmod2_unit_eq_one (c : (ZMod 2)ˣ) : c = 1 :=
  Units.ext ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (c : ZMod 2) c.ne_zero)

private lemma proj_rep_mk_zmod2 (v : Fin 5 → ZMod 2) (hv : v ≠ 0) :
    (Projectivization.mk (ZMod 2) v hv).rep = v := by
  have hmk : Projectivization.mk (ZMod 2) (Projectivization.mk (ZMod 2) v hv).rep
      (Projectivization.rep_ne_zero _) = Projectivization.mk (ZMod 2) v hv :=
    Projectivization.mk_rep _
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ _ _).mp hmk
  rw [zmod2_unit_eq_one c, one_smul] at hc
  exact hc.symm

/-- A point of the parabolic quadric `Q(4, 2) ⊆ PG(4, 2)`, represented by its unique nonzero
singular coordinate vector in `Fin 5 → ZMod 2`. -/
structure ParabolicQ42Point where
  /-- Unique nonzero coordinate vector in `Fin 5 → ZMod 2`. -/
  val : Fin 5 → ZMod 2
  /-- The coordinate vector is nonzero. -/
  ne_zero : val ≠ 0
  /-- The coordinate vector vanishes under `parabolicQ42Form`. -/
  singular : parabolicQ42Form val = 0

/-- Extensionality for `BlockIncidence.ParabolicQ42Point`. -/
@[ext] theorem ParabolicQ42Point.ext {p q : ParabolicQ42Point} (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

/-- `DecidableEq` on `BlockIncidence.ParabolicQ42Point`. -/
instance instDecidableEqParabolicQ42Point : DecidableEq ParabolicQ42Point :=
  fun p q ↦ decidable_of_iff (p.val = q.val) ⟨ParabolicQ42Point.ext, congrArg ParabolicQ42Point.val⟩

/-- Canonical equivalence between `ParabolicQ42Point` and the projective locus
`{p : ℙ (ZMod 2) (Fin 5 → ZMod 2) // IsOnParabolicQ42 p}`. -/
noncomputable def parabolicQ42PointEquivProj :
    ParabolicQ42Point ≃ {p : ℙ (ZMod 2) (Fin 5 → ZMod 2) // IsOnParabolicQ42 p} where
  toFun p := ⟨Projectivization.mk (ZMod 2) p.val p.ne_zero, by
    rw [isOnParabolicQ42_iff, proj_rep_mk_zmod2]; exact p.singular⟩
  invFun p := ⟨p.val.rep, p.val.rep_ne_zero, p.property⟩
  left_inv p := ParabolicQ42Point.ext (proj_rep_mk_zmod2 p.val p.ne_zero)
  right_inv p := Subtype.ext (Projectivization.mk_rep p.val)

/-- Forward evaluation of `BlockIncidence.parabolicQ42PointEquivProj`. -/
@[simp, grind =] lemma coe_parabolicQ42PointEquivProj_apply (p : ParabolicQ42Point) :
    (parabolicQ42PointEquivProj p : ℙ (ZMod 2) (Fin 5 → ZMod 2)) =
      Projectivization.mk (ZMod 2) p.val p.ne_zero := by rfl

/-- Inverse evaluation of `BlockIncidence.parabolicQ42PointEquivProj`. -/
@[simp, grind =] lemma val_parabolicQ42PointEquivProj_symm_apply
    (p : {p : ℙ (ZMod 2) (Fin 5 → ZMod 2) // IsOnParabolicQ42 p}) :
    (parabolicQ42PointEquivProj.symm p).val = p.val.rep := by rfl

private def lift4Fun (v : Fin 4 → ZMod 2) : Fin 5 → ZMod 2
  | 0 => v 0 | 1 => v 1 | 2 => v 2 | 3 => v 3 | 4 => v 0 * v 1 + v 2 * v 3

private lemma proj4_lift4 (v : Fin 4 → ZMod 2) : proj4Map (lift4Fun v) = v := by
  ext i; fin_cases i <;> rfl

private lemma parabolicQ42Form_lift4 (v : Fin 4 → ZMod 2) :
    parabolicQ42Form (lift4Fun v) = 0 := by
  simp only [parabolicQ42Form_apply, lift4Fun, zmod2_mul_self]; exact CharTwo.add_self_eq_zero _

private lemma lift4_proj4_of_singular {x : Fin 5 → ZMod 2} (hx : parabolicQ42Form x = 0) :
    lift4Fun (proj4Map x) = x := by
  ext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · have h4 : x 0 * x 1 + x 2 * x 3 + x 4 = 0 := by
      simpa [parabolicQ42Form_apply, zmod2_mul_self] using hx
    have : x 4 = x 0 * x 1 + x 2 * x 3 := by
      rw [← add_zero (x 4), ← CharTwo.add_self_eq_zero (x 0 * x 1 + x 2 * x 3)]
      linear_combination h4
    simpa [lift4Fun, proj4Map] using this.symm

private lemma proj4_ne_zero_of_singular {x : Fin 5 → ZMod 2} (hx0 : x ≠ 0)
    (hx : parabolicQ42Form x = 0) : proj4Map x ≠ 0 := fun h ↦
  hx0 (by rw [← lift4_proj4_of_singular hx, h]; ext i; fin_cases i <;> simp [lift4Fun])

private lemma lift4_add_of_symplectic_zero {v w : Fin 4 → ZMod 2}
    (h : symplecticFormF2 v w = 0) : lift4Fun (v + w) = lift4Fun v + lift4Fun w := by
  ext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [lift4Fun, Pi.add_apply]
    simp only [symplecticFormF2_apply] at h; linear_combination h

private lemma lift4_smul (c : ZMod 2) (v : Fin 4 → ZMod 2) :
    lift4Fun (c • v) = c • lift4Fun v := by
  ext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [lift4Fun, Pi.smul_apply, smul_eq_mul]
    linear_combination (v 0 * v 1 + v 2 * v 3) * zmod2_mul_self c

/-- Canonical point bijection `ParabolicQ42Point ≃ Fin 15` projecting from the nucleus `e₄` onto
the point set of `W(2)`. -/
def parabolicQ42PointEquivW2 : ParabolicQ42Point ≃ Fin 15 where
  toFun p := symplecticW2PointEquiv.symm
    ⟨proj4Map p.val, proj4_ne_zero_of_singular p.ne_zero p.singular⟩
  invFun x := ⟨lift4Fun (symplecticW2PointEquiv x).val,
    fun h ↦ (symplecticW2PointEquiv x).property
      (by rw [← proj4_lift4 (symplecticW2PointEquiv x).val, h, map_zero]),
    parabolicQ42Form_lift4 _⟩
  left_inv p := ParabolicQ42Point.ext <| by
    change lift4Fun (symplecticW2PointEquiv (symplecticW2PointEquiv.symm _)).val = p.val
    rw [Equiv.apply_symm_apply]; exact lift4_proj4_of_singular p.singular
  right_inv x := symplecticW2PointEquiv.injective <| by
    rw [Equiv.apply_symm_apply]; exact Subtype.ext (proj4_lift4 _)

/-- Coordinate formula for `parabolicQ42PointEquivW2` via projection onto the first four
coordinates. -/
@[simp, grind =] lemma symplecticW2Vec_parabolicQ42PointEquivW2 (p : ParabolicQ42Point) :
    symplecticW2Vec (parabolicQ42PointEquivW2 p) = fun i : Fin 4 ↦ p.val i.castSucc := by
  change (symplecticW2PointEquiv (symplecticW2PointEquiv.symm _)).val = _
  rw [Equiv.apply_symm_apply]; rfl

/-- `Fintype` instance on `ParabolicQ42Point` induced by `parabolicQ42PointEquivW2`. -/
instance instFintypeParabolicQ42Point : Fintype ParabolicQ42Point :=
  Fintype.ofEquiv (Fin 15) parabolicQ42PointEquivW2.symm

/-- `Q(4, 2)` has exactly `15` points. -/
@[simp, grind =] theorem card_parabolicQ42Point : Fintype.card ParabolicQ42Point = 15 := by
  rw [Fintype.card_congr parabolicQ42PointEquivW2, Fintype.card_fin]

/-- A line of `Q(4, 2) ⊆ PG(4, 2)`: a `2`-dimensional totally singular subspace of
`(Fin 5 → ZMod 2, parabolicQ42Form)`. -/
structure ParabolicQ42Line where
  /-- Underlying `2`-dimensional subspace of `Fin 5 → ZMod 2`. -/
  subspace : Submodule (ZMod 2) (Fin 5 → ZMod 2)
  /-- The subspace has dimension `2` over `ZMod 2`. -/
  finrank_eq : Module.finrank (ZMod 2) subspace = 2
  /-- Every vector in the subspace is singular for `parabolicQ42Form`. -/
  totallySingular : ∀ v ∈ subspace, parabolicQ42Form v = 0

/-- Extensionality for `BlockIncidence.ParabolicQ42Line`. -/
@[ext] theorem ParabolicQ42Line.ext {L₁ L₂ : ParabolicQ42Line} (h : L₁.subspace = L₂.subspace) :
    L₁ = L₂ := by cases L₁; cases L₂; cases h; rfl

private lemma isTotallyIsotropicPlane_map_proj4 (L : ParabolicQ42Line) :
    IsTotallyIsotropicPlane (L.subspace.map proj4Map) := by
  rw [isTotallyIsotropicPlane_iff]
  refine ⟨?_, ?_⟩
  · have hker : LinearMap.ker (proj4Map.domRestrict L.subspace) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨x, hx⟩ h0
      apply Subtype.ext
      by_contra hne
      exact proj4_ne_zero_of_singular hne (L.totallySingular x hx) h0
    have hr := LinearMap.finrank_range_add_finrank_ker (proj4Map.domRestrict L.subspace)
    rw [hker, finrank_bot, add_zero, L.finrank_eq] at hr
    have hrange : LinearMap.range (proj4Map.domRestrict L.subspace) = L.subspace.map proj4Map := by
      ext v
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
        Submodule.mem_map, exists_prop]
    rwa [← hrange]
  · rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩
    have hadd := parabolicQ42Form_add x y
    rw [L.totallySingular (x + y) (L.subspace.add_mem hx hy),
      L.totallySingular x hx, L.totallySingular y hy, zero_add, zero_add] at hadd
    exact hadd.symm

private def liftPlane (W : Submodule (ZMod 2) (Fin 4 → ZMod 2))
    (hW : IsTotallyIsotropicPlane W) : ParabolicQ42Line :=
  let f : W →ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
    ⟨⟨fun v ↦ lift4Fun v.val,
        fun v w ↦ lift4_add_of_symplectic_zero (hW.2 v.val v.property w.val w.property)⟩,
      fun c v ↦ lift4_smul c v.val⟩
  have hf_inj : Function.Injective f := fun v w h ↦ Subtype.ext <| by
    simpa [f, proj4_lift4] using congrArg proj4Map h
  ⟨LinearMap.range f, by rw [LinearMap.finrank_range_of_inj hf_inj, hW.1],
    fun _ ⟨v, hv⟩ ↦ hv ▸ parabolicQ42Form_lift4 v.val⟩

private lemma mem_liftPlane_iff (W : Submodule (ZMod 2) (Fin 4 → ZMod 2))
    (hW : IsTotallyIsotropicPlane W) (x : Fin 5 → ZMod 2) :
    x ∈ (liftPlane W hW).subspace ↔ ∃ v ∈ W, lift4Fun v = x := by
  simp only [liftPlane, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk, Subtype.exists,
    exists_prop]

/-- Canonical line bijection `ParabolicQ42Line ≃ Fin 15` identifying totally singular planes of
`Q(4, 2)` with totally isotropic planes of `W(2)`. -/
noncomputable def parabolicQ42LineEquivW2 : ParabolicQ42Line ≃ Fin 15 where
  toFun L := symplecticW2LineEquiv.symm
    ⟨L.subspace.map proj4Map, isTotallyIsotropicPlane_map_proj4 L⟩
  invFun l := liftPlane (symplecticW2LineEquiv l).val (symplecticW2LineEquiv l).property
  left_inv L := ParabolicQ42Line.ext <| by
    ext x
    rw [mem_liftPlane_iff]
    have heq : (symplecticW2LineEquiv (symplecticW2LineEquiv.symm
        ⟨L.subspace.map proj4Map, isTotallyIsotropicPlane_map_proj4 L⟩)).val =
        L.subspace.map proj4Map := by rw [Equiv.apply_symm_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [heq] at hv
      rcases hv with ⟨y, hy, rfl⟩
      rwa [lift4_proj4_of_singular (L.totallySingular y hy)]
    · intro hx
      refine ⟨proj4Map x, ?_, lift4_proj4_of_singular (L.totallySingular x hx)⟩
      rw [heq]; exact ⟨x, hx, rfl⟩
  right_inv l := symplecticW2LineEquiv.injective <| by
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext; ext v
    simp only [Submodule.mem_map, mem_liftPlane_iff]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by rw [proj4_lift4] at h; exact h ▸ hw,
      fun hv ↦ ⟨lift4Fun v, ⟨v, hv, rfl⟩, proj4_lift4 v⟩⟩

/-- `DecidableEq` on `BlockIncidence.ParabolicQ42Line` induced by `parabolicQ42LineEquivW2`. -/
noncomputable instance instDecidableEqParabolicQ42Line : DecidableEq ParabolicQ42Line :=
  fun L₁ L₂ ↦ decidable_of_iff (parabolicQ42LineEquivW2 L₁ = parabolicQ42LineEquivW2 L₂)
    ⟨fun h ↦ parabolicQ42LineEquivW2.injective h, congrArg parabolicQ42LineEquivW2⟩

/-- `Fintype` instance on `ParabolicQ42Line` induced by `parabolicQ42LineEquivW2`. -/
noncomputable instance instFintypeParabolicQ42Line : Fintype ParabolicQ42Line :=
  Fintype.ofEquiv (Fin 15) parabolicQ42LineEquivW2.symm

/-- `Q(4, 2)` has exactly `15` lines. -/
@[simp, grind =] theorem card_parabolicQ42Line : Fintype.card ParabolicQ42Line = 15 := by
  rw [Fintype.card_congr parabolicQ42LineEquivW2, Fintype.card_fin]

/-- Indexed line family of the parabolic quadric `Q(4, 2)`: the points of `Q(4, 2)` lying in
`L.subspace`. -/
noncomputable def parabolicQ42Lines (L : ParabolicQ42Line) : Finset ParabolicQ42Point :=
  @Finset.filter ParabolicQ42Point (fun p ↦ p.val ∈ L.subspace)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `BlockIncidence.parabolicQ42Lines`. -/
lemma parabolicQ42Lines_def (L : ParabolicQ42Line) :
    parabolicQ42Lines L = @Finset.filter ParabolicQ42Point (fun p ↦ p.val ∈ L.subspace)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

/-- A point `p` of `Q(4, 2)` lies on `parabolicQ42Lines L` iff `p.val ∈ L.subspace`. -/
@[simp, grind =] lemma mem_parabolicQ42Lines (p : ParabolicQ42Point) (L : ParabolicQ42Line) :
    p ∈ parabolicQ42Lines L ↔ p.val ∈ L.subspace := by
  simp [parabolicQ42Lines_def]

/-- Canonical incidence isomorphism between the parabolic quadric `Q(4, 2)` and the symplectic
generalized quadrangle `W(2)`. -/
noncomputable def parabolicQ42IsoSymplecticW2 :
    Iso parabolicQ42Lines symplecticW2Lines :=
  Iso.mkOfEquivs parabolicQ42PointEquivW2 parabolicQ42LineEquivW2 fun p L ↦ by
    rw [mem_symplecticW2Lines_iff_mem_subspace, mem_parabolicQ42Lines]
    have hsub : symplecticW2Subspace (parabolicQ42LineEquivW2 L) = L.subspace.map proj4Map := by
      rw [← coe_symplecticW2LineEquiv_apply]
      exact congrArg Subtype.val (symplecticW2LineEquiv.apply_symm_apply
        ⟨L.subspace.map proj4Map, isTotallyIsotropicPlane_map_proj4 L⟩)
    rw [hsub, coe_symplecticW2PointEquiv_apply, symplecticW2Vec_parabolicQ42PointEquivW2]
    constructor
    · rintro ⟨y, hy, hy_eq⟩
      have hproj : proj4Map y = proj4Map p.val := hy_eq
      have : p.val = y := by
        rw [← lift4_proj4_of_singular p.singular, ← hproj,
          lift4_proj4_of_singular (L.totallySingular y hy)]
      exact this ▸ hy
    · intro hp
      exact ⟨p.val, hp, rfl⟩

/-- Point-map evaluation of `BlockIncidence.parabolicQ42IsoSymplecticW2`. -/
@[simp, grind =] lemma parabolicQ42IsoSymplecticW2_pointEquiv :
    parabolicQ42IsoSymplecticW2.pointEquiv = parabolicQ42PointEquivW2 :=
  Iso.pointEquiv_mkOfEquivs _ _ _

/-- Line-map evaluation of `BlockIncidence.parabolicQ42IsoSymplecticW2`. -/
@[simp, grind =] lemma parabolicQ42IsoSymplecticW2_blockEquiv :
    Iso.blockEquiv parabolicQ42IsoSymplecticW2 = parabolicQ42LineEquivW2 :=
  Iso.blockEquiv_mkOfEquivs _ _ _

/-- The parabolic quadric `Q(4, 2)` realizes a generalized quadrangle `GQ(2, 2)`. -/
instance instIsGeneralizedQuadrangleParabolicQ42 :
    IsGeneralizedQuadrangle parabolicQ42Lines 2 2 :=
  Iso.isGeneralizedQuadrangle parabolicQ42IsoSymplecticW2.symm

end ParabolicQ42

/-! ### `3 × 3` grids and hyperbolic hyperplane sections `Q⁺(3, 2) ⊆ Q(4, 2)` -/

section ThreeByThreeGrid

/-- A `9`-point subset `T` of an incidence geometry `blocks : L → Finset P` in which every point
of `T` lies on exactly `2` lines contained in `T`; in a generalized quadrangle `GQ(2, 2)`, this
characterizes a `3 × 3` grid subquadrangle. -/
def IsThreeByThreeGrid {P L : Type*} (blocks : L → Finset P) (T : Finset P) : Prop :=
  T.card = 9 ∧ ∀ p ∈ T, Nat.card {l : L // p ∈ blocks l ∧ blocks l ⊆ T} = 2

/-- Characterization of `BlockIncidence.IsThreeByThreeGrid`. -/
lemma isThreeByThreeGrid_iff {P L : Type*}
    (blocks : L → Finset P) (T : Finset P) :
    IsThreeByThreeGrid blocks T ↔
      T.card = 9 ∧ ∀ p ∈ T, Nat.card {l : L // p ∈ blocks l ∧ blocks l ⊆ T} = 2 := by rfl

/-- `Finset.card` characterization of `BlockIncidence.IsThreeByThreeGrid`. -/
lemma isThreeByThreeGrid_iff_card {P L : Type*} [Fintype L] [DecidableEq P]
    (blocks : L → Finset P) (T : Finset P) :
    IsThreeByThreeGrid blocks T ↔
      T.card = 9 ∧ ∀ p ∈ T,
        (Finset.univ.filter (fun l : L ↦ p ∈ blocks l ∧ blocks l ⊆ T)).card = 2 := by
  simp only [isThreeByThreeGrid_iff, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `IsThreeByThreeGrid` transports cleanly along `BlockIncidence.Iso`. -/
theorem Iso.isThreeByThreeGrid_map_iff {P₁ B₁ P₂ B₂ : Type*}
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (e : Iso blocks₁ blocks₂) (T : Finset P₁) :
    IsThreeByThreeGrid blocks₂ (T.map e.pointEquiv.toEmbedding) ↔ IsThreeByThreeGrid blocks₁ T := by
  simp only [isThreeByThreeGrid_iff, Finset.card_map]
  refine and_congr_right fun _ ↦ ?_
  have hsub : ∀ l : B₁, blocks₂ (Iso.blockEquiv e l) ⊆ T.map e.pointEquiv.toEmbedding ↔
      blocks₁ l ⊆ T := fun l ↦
    ⟨fun h x hx ↦ let ⟨x', hx'T, heq⟩ := Finset.mem_map.mp (h ((Iso.mem_blocks_iff e x l).mpr hx))
        e.pointEquiv.injective heq ▸ hx'T,
     fun h y hy ↦ Finset.mem_map.mpr
        ⟨e.pointEquiv.symm y, h ((Iso.mem_blocks_symm_iff e y l).mpr hy),
          e.pointEquiv.apply_symm_apply y⟩⟩
  have heq_card : ∀ p : P₁,
      Nat.card {l : B₂ // e.pointEquiv p ∈ blocks₂ l ∧
        blocks₂ l ⊆ T.map e.pointEquiv.toEmbedding} =
      Nat.card {l : B₁ // p ∈ blocks₁ l ∧ blocks₁ l ⊆ T} := fun p ↦
    Nat.card_congr
      ⟨fun l ↦ ⟨(Iso.blockEquiv e).symm l.val,
          (Iso.mem_blocks_iff e p _).mp (by simpa using l.property.1),
          (hsub _).mp (by simpa using l.property.2)⟩,
       fun l ↦ ⟨Iso.blockEquiv e l.val, (Iso.mem_blocks_iff e p l.val).mpr l.property.1,
          (hsub l.val).mpr l.property.2⟩,
       fun l ↦ Subtype.ext ((Iso.blockEquiv e).apply_symm_apply l.val),
       fun l ↦ Subtype.ext ((Iso.blockEquiv e).symm_apply_apply l.val)⟩
  exact ⟨fun h p hp ↦ by rw [← heq_card p]; exact h (e.pointEquiv p) (Finset.mem_map_of_mem _ hp),
    fun h q hq ↦ by
      rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
      simp only [Equiv.coe_toEmbedding]; rw [heq_card p]; exact h p hp⟩

/-- Structural decomposition of any `3 × 3` grid `T` in a `GQ(2, 2)`: `T` is partitioned into
three pairwise disjoint lines `r₀, r₁, r₂`, all met transversely by a line `c₀ ⊆ T` through `p`. -/
private lemma grid_three_parallel_lines {P L : Type*} [Fintype L] [DecidableEq P]
    {blocks : L → Finset P} [hQ : IsGeneralizedQuadrangle blocks 2 2] {T : Finset P}
    (hT : IsThreeByThreeGrid blocks T) {p : P} (hp : p ∈ T) :
    ∃ r₀ r₁ r₂ c₀ : L,
      p ∈ blocks r₀ ∧ p ∈ blocks c₀ ∧ r₀ ≠ c₀ ∧
      blocks r₀ ⊆ T ∧ blocks r₁ ⊆ T ∧ blocks r₂ ⊆ T ∧ blocks c₀ ⊆ T ∧
      Disjoint (blocks r₀) (blocks r₁) ∧ Disjoint (blocks r₀) (blocks r₂) ∧
      Disjoint (blocks r₁) (blocks r₂) ∧
      (blocks c₀ ∩ blocks r₁).Nonempty ∧ (blocks c₀ ∩ blocks r₂).Nonempty ∧
      T = blocks r₀ ∪ blocks r₁ ∪ blocks r₂ := by
  classical
  have hTcard := (isThreeByThreeGrid_iff_card blocks T).mp hT
  have hp2 : 1 < (Finset.univ.filter fun l : L ↦ p ∈ blocks l ∧ blocks l ⊆ T).card := by
    rw [hTcard.2 p hp]; omega
  obtain ⟨r₀, hr₀, c₀, hc₀, hr₀c₀⟩ := Finset.one_lt_card.mp hp2
  rw [Finset.mem_filter] at hr₀ hc₀
  have hc₀_er : 1 < ((blocks c₀).erase p).card := by
    rw [Finset.card_erase_of_mem hc₀.2.1, hQ.card_lines c₀]; omega
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp hc₀_er
  rw [Finset.mem_erase] at ha₁ ha₂
  have hex_other : ∀ x ∈ blocks c₀, x ∈ T → ∃ m : L, m ≠ c₀ ∧ x ∈ blocks m ∧ blocks m ⊆ T := by
    intro x hx hxT
    have hmem : c₀ ∈ Finset.univ.filter (fun l : L ↦ x ∈ blocks l ∧ blocks l ⊆ T) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hc₀.2.2⟩
    have her : 0 < ((Finset.univ.filter (fun l : L ↦ x ∈ blocks l ∧ blocks l ⊆ T)).erase c₀).card :=
      by rw [Finset.card_erase_of_mem hmem, hTcard.2 x hxT]; omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp her
    rw [Finset.mem_erase, Finset.mem_filter] at hm
    exact ⟨m, hm.1, hm.2.2.1, hm.2.2.2⟩
  obtain ⟨r₁, hr₁_ne, ha₁r₁, hr₁T⟩ := hex_other a₁ ha₁.2 (hc₀.2.2 ha₁.2)
  obtain ⟨r₂, hr₂_ne, ha₂r₂, hr₂T⟩ := hex_other a₂ ha₂.2 (hc₀.2.2 ha₂.2)
  have hdisj : ∀ {x y : P} {m₁ m₂ : L}, x ≠ y → x ∈ blocks c₀ → y ∈ blocks c₀ →
      m₁ ≠ c₀ → m₂ ≠ c₀ → x ∈ blocks m₁ → y ∈ blocks m₂ → Disjoint (blocks m₁) (blocks m₂) := by
    intro x y m₁ m₂ hxy hx hy hm₁ hm₂ hxm₁ hym₂
    rw [Finset.disjoint_left]; intro z hzm₁ hzm₂
    have hz_c₀ := IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear
      (blocks := blocks) (s := 2) (t := 2) hxy hx hy ⟨m₁, hzm₁, hxm₁⟩ ⟨m₂, hzm₂, hym₂⟩
    have hzx : z = x := by
      by_contra hne; exact hm₁ (IsGeneralizedQuadrangle.line_eq_of_mem (blocks := blocks)
        (s := 2) (t := 2) hne hzm₁ hxm₁ hz_c₀ hx)
    exact hm₂ (IsGeneralizedQuadrangle.line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      hxy (hzx ▸ hzm₂) hym₂ hx hy)
  have hd01 := hdisj ha₁.1.symm hc₀.2.1 ha₁.2 hr₀c₀ hr₁_ne hr₀.2.1 ha₁r₁
  have hd02 := hdisj ha₂.1.symm hc₀.2.1 ha₂.2 hr₀c₀ hr₂_ne hr₀.2.1 ha₂r₂
  have hd12 := hdisj ha₁₂ ha₁.2 ha₂.2 hr₁_ne hr₂_ne ha₁r₁ ha₂r₂
  have hcard_u : (blocks r₀ ∪ blocks r₁ ∪ blocks r₂).card = 9 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01, hQ.card_lines r₀, hQ.card_lines r₁, hQ.card_lines r₂]
  have hT_eq : T = blocks r₀ ∪ blocks r₁ ∪ blocks r₂ :=
    (Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.union_subset hr₀.2.2 hr₁T) hr₂T)
      (by rw [hcard_u, hTcard.1])).symm
  exact ⟨r₀, r₁, r₂, c₀, hr₀.2.1, hc₀.2.1, hr₀c₀, hr₀.2.2, hr₁T, hr₂T, hc₀.2.2,
    hd01, hd02, hd12, ⟨a₁, Finset.mem_inter.mpr ⟨ha₁.2, ha₁r₁⟩⟩,
    ⟨a₂, Finset.mem_inter.mpr ⟨ha₂.2, ha₂r₂⟩⟩, hT_eq⟩

/-- Every point `p` of a `3 × 3` grid `T` in a `GQ(2, 2)` lies on a unique line not contained in
`T`. -/
theorem IsThreeByThreeGrid.existsUnique_external_line {P L : Type*} [Fintype L]
    {blocks : L → Finset P} [hQ : IsGeneralizedQuadrangle blocks 2 2] {T : Finset P}
    (hT : IsThreeByThreeGrid blocks T) {p : P} (hp : p ∈ T) :
    ∃! l : L, p ∈ blocks l ∧ ¬ blocks l ⊆ T := by
  classical
  let inT := Finset.univ.filter fun l : L ↦ p ∈ blocks l ∧ blocks l ⊆ T
  have hsub : inT ⊆ pointPencil blocks p := fun l hl ↦
    (mem_pointPencil blocks).mpr (Finset.mem_filter.mp hl).2.1
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  have hcard1 : (pointPencil blocks p \ inT).card = 1 := by
    have hin : inT.card = 2 := ((isThreeByThreeGrid_iff_card blocks T).mp hT).2 p hp
    have hp3 := hQ.card_pointPencil p
    omega
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcard1
  have hl_mem : l ∈ pointPencil blocks p \ inT := hl ▸ Finset.mem_singleton_self l
  rw [Finset.mem_sdiff, mem_pointPencil] at hl_mem
  refine ⟨l, ⟨hl_mem.1, fun h ↦ hl_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_mem.1, h⟩)⟩,
    fun l' ⟨hpl', hl'not⟩ ↦ Finset.mem_singleton.mp (hl ▸ Finset.mem_sdiff.mpr
      ⟨(mem_pointPencil blocks).mpr hpl', fun h ↦ hl'not (Finset.mem_filter.mp h).2.2⟩)⟩

/-- An external line through `p ∈ T` of a `3 × 3` grid `T` in a `GQ(2, 2)` meets `T` only at `p`. -/
theorem IsThreeByThreeGrid.eq_of_mem_external_line {P L : Type*} [Fintype L]
    {blocks : L → Finset P} [hQ : IsGeneralizedQuadrangle blocks 2 2] {T : Finset P}
    (hT : IsThreeByThreeGrid blocks T) {p q : P} {l : L}
    (hp : p ∈ T) (hpl : p ∈ blocks l) (hl : ¬ blocks l ⊆ T)
    (hqT : q ∈ T) (hql : q ∈ blocks l) : q = p := by
  classical
  by_contra hqp
  obtain ⟨r₀, r₁, r₂, c₀, hpr₀, hpc₀, _, hr₀T, _, _, hc₀T,
    hd01, hd02, _, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hT_eq⟩ := grid_three_parallel_lines hT hp
  rw [Finset.mem_inter] at ha₁ ha₂
  rw [hT_eq, Finset.mem_union, Finset.mem_union] at hqT
  rcases hqT with (hqr₀ | hqr₁) | hqr₂
  · exact hl ((IsGeneralizedQuadrangle.line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      hqp hql hpl hqr₀ hpr₀) ▸ hr₀T)
  · have hqa₁ := (hQ.existsUnique_collinear_on_line p r₁ (Finset.disjoint_left.mp hd01 hpr₀)).unique
      ⟨hqr₁, l, hpl, hql⟩ ⟨ha₁.2, c₀, hpc₀, ha₁.1⟩
    exact hl ((IsGeneralizedQuadrangle.line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      hqp hql hpl (hqa₁ ▸ ha₁.1) hpc₀) ▸ hc₀T)
  · have hqa₂ := (hQ.existsUnique_collinear_on_line p r₂ (Finset.disjoint_left.mp hd02 hpr₀)).unique
      ⟨hqr₂, l, hpl, hql⟩ ⟨ha₂.2, c₀, hpc₀, ha₂.1⟩
    exact hl ((IsGeneralizedQuadrangle.line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      hqp hql hpl (hqa₂ ▸ ha₂.1) hpc₀) ▸ hc₀T)

/-- The set of external chambers `{(p, l) | p ∈ T, p ∈ blocks l, ¬ blocks l ⊆ T}` of a `3 × 3`
grid `T` in a `GQ(2, 2)` has cardinality `9`. -/
theorem IsThreeByThreeGrid.card_external_chambers_eq_nine {P L : Type*} [Fintype L]
    {blocks : L → Finset P} [IsGeneralizedQuadrangle blocks 2 2] {T : Finset P}
    (hT : IsThreeByThreeGrid blocks T) :
    Nat.card {c : P × L // c.1 ∈ T ∧ c.1 ∈ blocks c.2 ∧ ¬ blocks c.2 ⊆ T} = 9 := by
  let he : {c : P × L // c.1 ∈ T ∧ c.1 ∈ blocks c.2 ∧ ¬ blocks c.2 ⊆ T} ≃ {p : P // p ∈ T} :=
    ⟨fun c ↦ ⟨c.val.1, c.property.1⟩,
     fun p ↦ ⟨(p.val, (hT.existsUnique_external_line p.property).choose), p.property,
       (hT.existsUnique_external_line p.property).choose_spec.1⟩,
     fun c ↦ Subtype.ext (Prod.ext rfl ((hT.existsUnique_external_line c.property.1).unique
       (hT.existsUnique_external_line c.property.1).choose_spec.1 c.property.2)),
     fun _ ↦ rfl⟩
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe, hT.1]

/-- Any two external chambers `(p, l)` and `(p', l')` of a `3 × 3` grid `T` in a `GQ(2, 2)` are
non-opposite: either `p` and `p'` are collinear, or `blocks l` and `blocks l'` intersect. -/
theorem IsThreeByThreeGrid.external_chambers_non_opposite {P L : Type*} [Fintype L]
    {blocks : L → Finset P} [hQ : IsGeneralizedQuadrangle blocks 2 2] {T : Finset P}
    (hT : IsThreeByThreeGrid blocks T) {p p' : P} {l l' : L}
    (hp : p ∈ T) (hpl : p ∈ blocks l) (hl : ¬ blocks l ⊆ T)
    (hp' : p' ∈ T) (hpl' : p' ∈ blocks l') (hl' : ¬ blocks l' ⊆ T) :
    Collinear blocks p p' ∨ ∃ z : P, z ∈ blocks l ∧ z ∈ blocks l' := by
  by_cases hcol : Collinear blocks p p'
  · exact Or.inl hcol
  · right
    obtain ⟨z, ⟨hzl, k, hp'k, hzk⟩, _⟩ :=
      hQ.existsUnique_collinear_on_line p' l (fun h ↦ hcol ⟨l, hpl, h⟩)
    have hz_not_T : z ∉ T := fun hzT ↦
      hcol ⟨k, (hT.eq_of_mem_external_line hp hpl hl hzT hzl) ▸ hzk, hp'k⟩
    have hk_eq : k = l' := (hT.existsUnique_external_line hp').unique
      ⟨hp'k, fun hkT ↦ hz_not_T (hkT hzk)⟩ ⟨hpl', hl'⟩
    exact ⟨z, hzl, hk_eq ▸ hzk⟩

/-- Outside any `3 × 3` grid `T` in a `GQ(2, 2)`, there are exactly `6` points. -/
theorem IsThreeByThreeGrid.card_compl_eq_six {P L : Type*} [Fintype P] [DecidableEq P]
    [Fintype L] {blocks : L → Finset P} [IsGeneralizedQuadrangle blocks 2 2] {T : Finset P}
    (hT : IsThreeByThreeGrid blocks T) : (Finset.univ \ T).card = 6 := by
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have hP := IsGeneralizedQuadrangle.card_points_eq (blocks := blocks) (s := 2) (t := 2)
  rw [Finset.card_univ, hP, hT.1] at hsum; omega

/-- Every point `x ∉ T` outside a `3 × 3` grid `T` in a `GQ(2, 2)` lies on `3` lines each meeting
`T` in a unique point, and any two distinct points of `T` collinear with `x` are non-collinear. -/
theorem IsThreeByThreeGrid.external_point_lines_meet_grid {P L : Type*} [Fintype L]
    {blocks : L → Finset P} [hQ : IsGeneralizedQuadrangle blocks 2 2] {T : Finset P}
    (hT : IsThreeByThreeGrid blocks T) {x : P} (hx : x ∉ T) :
    (∀ l : L, x ∈ blocks l → ∃! p : P, p ∈ T ∧ p ∈ blocks l) ∧
    ∀ {p₁ p₂ : P}, p₁ ∈ T → p₂ ∈ T → p₁ ≠ p₂ →
      Collinear blocks x p₁ → Collinear blocks x p₂ → ¬ Collinear blocks p₁ p₂ := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [hT.1]; omega)
  obtain ⟨r₀, r₁, r₂, _, _, _, _, hr₀T, hr₁T, hr₂T, _, hd01, hd02, hd12, _, _, _⟩ :=
    grid_three_parallel_lines hT hp₀
  refine ⟨fun l hxl ↦ ?_, fun hp₁ hp₂ hne hx₁ hx₂ ⟨m, hm₁, hm₂⟩ ↦ hne <|
    hT.eq_of_mem_external_line hp₂ hm₂
      (fun hsub ↦ hx (hsub (IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear
        (blocks := blocks) (s := 2) (t := 2) hne hm₁ hm₂ hx₁ hx₂))) hp₁ hm₁⟩
  have hl_not : ¬ blocks l ⊆ T := fun hsub ↦ hx (hsub hxl)
  obtain ⟨y₀, ⟨hy₀r₀, k₀, hxk₀, hy₀k₀⟩, _⟩ :=
    hQ.existsUnique_collinear_on_line x r₀ (fun h ↦ hx (hr₀T h))
  obtain ⟨y₁, ⟨hy₁r₁, k₁, hxk₁, hy₁k₁⟩, _⟩ :=
    hQ.existsUnique_collinear_on_line x r₁ (fun h ↦ hx (hr₁T h))
  obtain ⟨y₂, ⟨hy₂r₂, k₂, hxk₂, hy₂k₂⟩, _⟩ :=
    hQ.existsUnique_collinear_on_line x r₂ (fun h ↦ hx (hr₂T h))
  have hk_not : ∀ {k : L}, x ∈ blocks k → ¬ blocks k ⊆ T := fun hxk hsub ↦ hx (hsub hxk)
  have hk01 : k₀ ≠ k₁ := fun h ↦ Finset.disjoint_left.mp hd01 hy₀r₀
    ((hT.eq_of_mem_external_line (hr₁T hy₁r₁) hy₁k₁ (hk_not hxk₁) (hr₀T hy₀r₀) (h ▸ hy₀k₀)) ▸ hy₁r₁)
  have hk02 : k₀ ≠ k₂ := fun h ↦ Finset.disjoint_left.mp hd02 hy₀r₀
    ((hT.eq_of_mem_external_line (hr₂T hy₂r₂) hy₂k₂ (hk_not hxk₂) (hr₀T hy₀r₀) (h ▸ hy₀k₀)) ▸ hy₂r₂)
  have hk12 : k₁ ≠ k₂ := fun h ↦ Finset.disjoint_left.mp hd12 hy₁r₁
    ((hT.eq_of_mem_external_line (hr₂T hy₂r₂) hy₂k₂ (hk_not hxk₂) (hr₁T hy₁r₁) (h ▸ hy₁k₁)) ▸ hy₂r₂)
  have hsub : ({k₀, k₁, k₂} : Finset L) ⊆ pointPencil blocks x := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [mem_pointPencil]; rcases hk with rfl | rfl | rfl <;> assumption
  have hcard3 : ({k₀, k₁, k₂} : Finset L).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hk01, hk02]),
      Finset.card_insert_of_notMem (by simp [hk12]), Finset.card_singleton]
  have hl_in : l ∈ ({k₀, k₁, k₂} : Finset L) :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hQ.card_pointPencil x, hcard3])) ▸
      (mem_pointPencil blocks).mpr hxl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl_in
  rcases hl_in with rfl | rfl | rfl
  · exact ⟨y₀, ⟨hr₀T hy₀r₀, hy₀k₀⟩, fun p ⟨hpT, hpk⟩ ↦
      hT.eq_of_mem_external_line (hr₀T hy₀r₀) hy₀k₀ hl_not hpT hpk⟩
  · exact ⟨y₁, ⟨hr₁T hy₁r₁, hy₁k₁⟩, fun p ⟨hpT, hpk⟩ ↦
      hT.eq_of_mem_external_line (hr₁T hy₁r₁) hy₁k₁ hl_not hpT hpk⟩
  · exact ⟨y₂, ⟨hr₂T hy₂r₂, hy₂k₂⟩, fun p ⟨hpT, hpk⟩ ↦
      hT.eq_of_mem_external_line (hr₂T hy₂r₂) hy₂k₂ hl_not hpT hpk⟩

/-- A hyperplane `H ≤ (Fin 5 → ZMod 2)` is a hyperbolic section of `Q(4, 2)` if it has
dimension `4`, avoids the nucleus `e₄ = (0, 0, 0, 0, 1)`, and contains `9` points of `Q(4, 2)`. -/
def IsHyperbolicSectionQ42 (H : Submodule (ZMod 2) (Fin 5 → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) H = 4 ∧
  (Pi.single 4 (1 : ZMod 2) : Fin 5 → ZMod 2) ∉ H ∧
  Nat.card {p : ParabolicQ42Point // p.val ∈ H} = 9

/-- Characterization of `BlockIncidence.IsHyperbolicSectionQ42`. -/
lemma isHyperbolicSectionQ42_iff (H : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :
    IsHyperbolicSectionQ42 H ↔
      Module.finrank (ZMod 2) H = 4 ∧
      (Pi.single 4 (1 : ZMod 2) : Fin 5 → ZMod 2) ∉ H ∧
      Nat.card {p : ParabolicQ42Point // p.val ∈ H} = 9 := by rfl

private def dotFunctional (a : Fin 5 → ZMod 2) : (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i : Fin 5, a i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotFunctional_single_right (a : Fin 5 → ZMod 2) (i : Fin 5) (r : ZMod 2) :
    dotFunctional a (Pi.single i r) = a i * r := by
  simp [dotFunctional, Pi.single_apply]

private lemma dotFunctional_single_left (i : Fin 5) (x : Fin 5 → ZMod 2) :
    dotFunctional (Pi.single i 1) x = x i := by
  simp [dotFunctional, Pi.single_apply]

private lemma finrank_ker_dotFunctional {a : Fin 5 → ZMod 2} (ha : a ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (dotFunctional a)) = 4 := by
  have hsurj : LinearMap.range (dotFunctional a) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro r
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hi1 : a i = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) (a i) hi
    refine ⟨Pi.single i r, ?_⟩
    simp [dotFunctional, Pi.single_apply, hi1]
  have hr := LinearMap.finrank_range_add_finrank_ker (dotFunctional a)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr; omega

private lemma exists_hyperplane_eq_ker_dotFunctional {H : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hH : Module.finrank (ZMod 2) H = 4) :
    ∃ a : Fin 5 → ZMod 2, a ≠ 0 ∧ H = LinearMap.ker (dotFunctional a) := by
  let evalMap : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (H →ₗ[ZMod 2] ZMod 2) :=
    ⟨⟨fun a ↦ (dotFunctional a).domRestrict H,
      fun a b ↦ by ext ⟨x, _⟩; simp [dotFunctional, add_mul, Finset.sum_add_distrib]⟩,
     fun c a ↦ by
       ext ⟨x, _⟩
       simp only [LinearMap.domRestrict_apply, LinearMap.smul_apply, dotFunctional,
         LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
         Finset.mul_sum]
       exact Finset.sum_congr rfl fun i _ ↦ by ring⟩
  have hr := LinearMap.finrank_range_add_finrank_ker evalMap
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range evalMap) ≤ 4 :=
    (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_linearMap_self, hH])
  rw [Module.finrank_fin_fun] at hr
  have hker_ne : LinearMap.ker evalMap ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hr; omega
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨a, ha_ne, Submodule.eq_of_le_of_finrank_eq
    (fun x hx ↦ show evalMap a ⟨x, hx⟩ = 0 by rw [LinearMap.mem_ker.mp ha_mem]; rfl)
    (by rw [hH, finrank_ker_dotFunctional ha_ne])⟩

private def w2HyperplaneFinset (a : Fin 5 → ZMod 2) : Finset (Fin 15) :=
  Finset.univ.filter fun x : Fin 15 ↦ dotFunctional a (lift4Fun (symplecticW2Vec x)) == 0

private def w2GridOfPair (r₀ r₁ : Fin 15) : Finset (Fin 15) :=
  (symplecticW2Lines r₀).biUnion fun x ↦ Finset.univ.filter fun z : Fin 15 ↦
    ∃ l : Fin 15, x ∈ symplecticW2Lines l ∧
      (symplecticW2Lines l ∩ symplecticW2Lines r₁).Nonempty ∧ z ∈ symplecticW2Lines l

private lemma w2HyperplaneFinset_isGrid_of_card_nine (a : Fin 5 → ZMod 2)
    (ha4 : a 4 = 1) (hcard : (w2HyperplaneFinset a).card = 9) :
    ∀ p ∈ w2HyperplaneFinset a,
      (Finset.univ.filter fun l : Fin 15 ↦
        p ∈ symplecticW2Lines l ∧ symplecticW2Lines l ⊆ w2HyperplaneFinset a).card = 2 := by
  decide +revert

private lemma w2GridOfPair_eq_hyperplane (r₀ r₁ : Fin 15)
    (hdisj : Disjoint (symplecticW2Lines r₀) (symplecticW2Lines r₁)) :
    ∃ a : Fin 5 → ZMod 2, a 4 = 1 ∧ (w2HyperplaneFinset a).card = 9 ∧
      w2GridOfPair r₀ r₁ = w2HyperplaneFinset a := by
  revert hdisj; fin_cases r₀ <;> revert r₁ <;> decide

private lemma mem_w2HyperplaneFinset_iff (a : Fin 5 → ZMod 2) (p : ParabolicQ42Point) :
    parabolicQ42PointEquivW2 p ∈ w2HyperplaneFinset a ↔
      p.val ∈ LinearMap.ker (dotFunctional a) := by
  simp only [w2HyperplaneFinset, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq,
    LinearMap.mem_ker, symplecticW2Vec_parabolicQ42PointEquivW2]
  have hv : lift4Fun (fun i : Fin 4 ↦ p.val i.castSucc) = p.val :=
    lift4_proj4_of_singular p.singular
  rw [hv]

private lemma card_ker_dotFunctional_eq (a : Fin 5 → ZMod 2) :
    Nat.card {p : ParabolicQ42Point // p.val ∈ LinearMap.ker (dotFunctional a)} =
      (w2HyperplaneFinset a).card := by
  let he : {p : ParabolicQ42Point // p.val ∈ LinearMap.ker (dotFunctional a)} ≃
      {x : Fin 15 // x ∈ w2HyperplaneFinset a} :=
    ⟨fun p ↦ ⟨parabolicQ42PointEquivW2 p.val,
       (mem_w2HyperplaneFinset_iff a p.val).mpr p.property⟩,
     fun x ↦ ⟨parabolicQ42PointEquivW2.symm x.val,
       (mem_w2HyperplaneFinset_iff a _).mp (by simp [x.property])⟩,
     fun p ↦ Subtype.ext (parabolicQ42PointEquivW2.symm_apply_apply p.val),
     fun x ↦ Subtype.ext (parabolicQ42PointEquivW2.apply_symm_apply x.val)⟩
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma w2_grid_line_meets_r1 {TW2 : Finset (Fin 15)} {r₀ r₁ r₂ c : Fin 15}
    (hT_eq : TW2 = symplecticW2Lines r₀ ∪ symplecticW2Lines r₁ ∪ symplecticW2Lines r₂)
    (hc_sub : symplecticW2Lines c ⊆ TW2) (hc_ne_r₀ : c ≠ r₀) (hc_ne_r₂ : c ≠ r₂) :
    (symplecticW2Lines c ∩ symplecticW2Lines r₁).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hc3 := instIsGeneralizedQuadrangleSymplecticW2.card_lines c
  have hle₀ := IsGeneralizedQuadrangle.card_inter_lines_le_one
    (blocks := symplecticW2Lines) (s := 2) (t := 2) hc_ne_r₀
  have hle₂ := IsGeneralizedQuadrangle.card_inter_lines_le_one
    (blocks := symplecticW2Lines) (s := 2) (t := 2) hc_ne_r₂
  have hsub_u : symplecticW2Lines c ⊆
      (symplecticW2Lines c ∩ symplecticW2Lines r₀) ∪
      (symplecticW2Lines c ∩ symplecticW2Lines r₂) := fun w hw ↦ by
    have hwT := hc_sub hw
    rw [hT_eq, Finset.mem_union, Finset.mem_union] at hwT
    rcases hwT with (hw0 | hw1) | hw2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hw0⟩)
    · exact False.elim (Finset.notMem_empty w (hempty ▸ Finset.mem_inter.mpr ⟨hw, hw1⟩))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hw2⟩)
  have hcard_le := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
  omega

/-- Characterization of `3 × 3` grids in `Q(4, 2)`: a point set `T` of `Q(4, 2)` is a `3 × 3`
grid iff it is the intersection of `Q(4, 2)` with a hyperbolic hyperplane `H ⊆ PG(4, 2)`. -/
theorem isThreeByThreeGrid_parabolicQ42_iff_hyperbolicSection (T : Finset ParabolicQ42Point) :
    IsThreeByThreeGrid parabolicQ42Lines T ↔
      ∃ H : Submodule (ZMod 2) (Fin 5 → ZMod 2),
        IsHyperbolicSectionQ42 H ∧ ∀ p : ParabolicQ42Point, p ∈ T ↔ p.val ∈ H := by
  constructor
  · intro hT
    set TW2 := T.map parabolicQ42IsoSymplecticW2.pointEquiv.toEmbedding
    have hTW2 : IsThreeByThreeGrid symplecticW2Lines TW2 :=
      (Iso.isThreeByThreeGrid_map_iff parabolicQ42IsoSymplecticW2 T).mpr hT
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [hTW2.1]; omega)
    obtain ⟨r₀, r₁, r₂, _, _, _, _, hr₀T, _, _, _, hd01, hd02, _, _, _, hT_eq⟩ :=
      grid_three_parallel_lines hTW2 hp₀
    obtain ⟨a, ha4, hcard_a, hgrid_eq⟩ := w2GridOfPair_eq_hyperplane r₀ r₁ hd01
    have hTW2_eq_grid : TW2 = w2GridOfPair r₀ r₁ := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hgrid_eq, hcard_a, hTW2.1])
      rw [w2GridOfPair, Finset.mem_biUnion]
      by_cases hzr₀ : z ∈ symplecticW2Lines r₀
      · have hmem : r₀ ∈ Finset.univ.filter
            (fun l : Fin 15 ↦ z ∈ symplecticW2Lines l ∧ symplecticW2Lines l ⊆ TW2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzr₀, hr₀T⟩
        have her : 0 < ((Finset.univ.filter (fun l : Fin 15 ↦
            z ∈ symplecticW2Lines l ∧ symplecticW2Lines l ⊆ TW2)).erase r₀).card := by
          rw [Finset.card_erase_of_mem hmem,
            ((isThreeByThreeGrid_iff_card symplecticW2Lines TW2).mp hTW2).2 z hz]; omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp her
        rw [Finset.mem_erase, Finset.mem_filter] at hc
        have hmeet := w2_grid_line_meets_r1 hT_eq hc.2.2.2 hc.1
          (fun h ↦ Finset.disjoint_left.mp hd02 hzr₀ (h ▸ hc.2.2.1))
        exact ⟨z, hzr₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc.2.2.1, hmeet, hc.2.2.1⟩⟩
      · obtain ⟨x, ⟨hxr₀, c, hzc, hxc⟩, _⟩ :=
          instIsGeneralizedQuadrangleSymplecticW2.existsUnique_collinear_on_line z r₀ hzr₀
        have hc_sub : symplecticW2Lines c ⊆ TW2 := by
          by_contra hc_not
          exact hzr₀ (hTW2.eq_of_mem_external_line (hr₀T hxr₀) hxc hc_not hz hzc ▸ hxr₀)
        have hmeet := w2_grid_line_meets_r1 hT_eq hc_sub (fun h ↦ hzr₀ (h ▸ hzc))
          (fun h ↦ Finset.disjoint_left.mp hd02 hxr₀ (h ▸ hxc))
        exact ⟨x, hxr₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hxc, hmeet, hzc⟩⟩
    have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha4
    refine ⟨LinearMap.ker (dotFunctional a),
      ⟨finrank_ker_dotFunctional ha_ne,
        by simp [LinearMap.mem_ker, dotFunctional_single_right, ha4],
        by rw [card_ker_dotFunctional_eq, hcard_a]⟩, fun p ↦ ?_⟩
    rw [← mem_w2HyperplaneFinset_iff, ← hgrid_eq, ← hTW2_eq_grid]; simp [TW2]
  · rintro ⟨H, ⟨hdim, he4, hcard9⟩, hTmem⟩
    obtain ⟨a, ha_ne, rfl⟩ := exists_hyperplane_eq_ker_dotFunctional hdim
    have ha4 : a 4 = 1 :=
      (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) (a 4)
        (by simpa [LinearMap.mem_ker, dotFunctional_single_right] using he4)
    have hTW2_eq : T.map parabolicQ42IsoSymplecticW2.pointEquiv.toEmbedding =
        w2HyperplaneFinset a := by
      ext x
      simp only [Finset.mem_map, parabolicQ42IsoSymplecticW2_pointEquiv, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ (mem_w2HyperplaneFinset_iff a p).mpr ((hTmem p).mp hp),
        fun hx ↦ ⟨parabolicQ42PointEquivW2.symm x,
          (hTmem _).mpr ((mem_w2HyperplaneFinset_iff a _).mp (by simp [hx])),
          parabolicQ42PointEquivW2.apply_symm_apply x⟩⟩
    have hcard_a : (w2HyperplaneFinset a).card = 9 := by
      rwa [card_ker_dotFunctional_eq] at hcard9
    rw [← Iso.isThreeByThreeGrid_map_iff parabolicQ42IsoSymplecticW2 T, hTW2_eq,
      isThreeByThreeGrid_iff_card]
    exact ⟨hcard_a, w2HyperplaneFinset_isGrid_of_card_nine a ha4 hcard_a⟩

/-- The parabolic quadric `Q(4, 2)` admits a `3 × 3` grid, namely the hyperbolic hyperplane
section `{x ∈ Q(4, 2) | x₄ = 0}`. -/
theorem exists_isThreeByThreeGrid_parabolicQ42 :
    ∃ T : Finset ParabolicQ42Point, IsThreeByThreeGrid parabolicQ42Lines T := by
  let a : Fin 5 → ZMod 2 := Pi.single 4 1
  have ha_ne : a ≠ 0 := by decide
  have hcard_a : (w2HyperplaneFinset a).card = 9 := by decide
  refine ⟨Finset.univ.filter (fun p : ParabolicQ42Point ↦ p.val 4 = 0), ?_⟩
  rw [isThreeByThreeGrid_parabolicQ42_iff_hyperbolicSection]
  refine ⟨LinearMap.ker (dotFunctional a),
    ⟨finrank_ker_dotFunctional ha_ne,
      by simp [a, LinearMap.mem_ker, dotFunctional_single_left],
      by rw [card_ker_dotFunctional_eq, hcard_a]⟩,
    fun p ↦ by simp [a, LinearMap.mem_ker, dotFunctional_single_left]⟩

/-- The empty set is not a `3 × 3` grid in `Q(4, 2)`. -/
theorem not_isThreeByThreeGrid_empty_parabolicQ42 :
    ¬ IsThreeByThreeGrid parabolicQ42Lines ∅ := fun h ↦ by have := h.1; simp at this

/-- The zero subspace is not a hyperbolic section of `Q(4, 2)`. -/
theorem not_isHyperbolicSectionQ42_bot :
    ¬ IsHyperbolicSectionQ42 (⊥ : Submodule (ZMod 2) (Fin 5 → ZMod 2)) := fun h ↦ by
  have := h.1; simp at this

end ThreeByThreeGrid

end BlockIncidence

/-! ### Uniqueness of `GQ(2, 2)` and corollaries -/

namespace IsGeneralizedQuadrangle
open BlockIncidence

private def stdGQ22Lines : Fin 15 → Finset (Fin 15)
  | 0  => {0, 3, 6}  | 1  => {0, 4, 7}  | 2  => {0, 5, 8}
  | 3  => {1, 3, 9}  | 4  => {1, 4, 10} | 5  => {1, 5, 11}
  | 6  => {2, 3, 12} | 7  => {2, 4, 13} | 8  => {2, 5, 14}
  | 9  => {9, 7, 14} | 10 => {9, 8, 13} | 11 => {10, 6, 14}
  | 12 => {10, 8, 12}| 13 => {11, 6, 13}| 14 => {11, 7, 12}

private lemma stdGQ22Lines_injective : Function.Injective stdGQ22Lines := by decide

private lemma exists_third_point_on_line {P : Type*} [DecidableEq P] {s : Finset P}
    (hs : s.card = 3) {x y : P} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ∃ z : P, z ∈ s ∧ z ≠ x ∧ z ≠ y ∧ s = {x, y, z} := by
  have her : ((s.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx, hs]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp her
  have hz_mem : z ∈ (s.erase x).erase y := hz ▸ Finset.mem_singleton_self z
  rw [Finset.mem_erase, Finset.mem_erase] at hz_mem
  rcases hz_mem with ⟨hzy, hzx, hzs⟩
  refine ⟨z, hzs, hzx, hzy, ?_⟩
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hw ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
  by_cases hwx : w = x; · exact Or.inl hwx
  by_cases hwy : w = y; · exact Or.inr (Or.inl hwy)
  exact Or.inr (Or.inr (Finset.mem_singleton.mp
    (hz ▸ Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩)))

private lemma exists_third_line_at_point {P L : Type*} [Fintype L] [DecidableEq L]
    {blocks : L → Finset P} [hQ : IsGeneralizedQuadrangle blocks 2 2]
    {p : P} {l₁ l₂ : L} (hl₁ : p ∈ blocks l₁) (hl₂ : p ∈ blocks l₂) (hne : l₁ ≠ l₂) :
    ∃ l₃ : L, p ∈ blocks l₃ ∧ l₃ ≠ l₁ ∧ l₃ ≠ l₂ ∧ pointPencil blocks p = {l₁, l₂, l₃} := by
  obtain ⟨l₃, hl₃, h31, h32, heq⟩ := exists_third_point_on_line (hQ.card_pointPencil p)
    ((mem_pointPencil blocks).mpr hl₁) ((mem_pointPencil blocks).mpr hl₂) hne
  exact ⟨l₃, (mem_pointPencil blocks).mp hl₃, h31, h32, heq⟩

private lemma fin15_same_group {x y : Fin 15}
    (h0 : x ∈ ({0, 3, 4, 5, 6, 7, 8} : Finset (Fin 15)) ↔
          y ∈ ({0, 3, 4, 5, 6, 7, 8} : Finset (Fin 15)))
    (h1 : x ∈ ({1, 3, 4, 5, 9, 10, 11} : Finset (Fin 15)) ↔
          y ∈ ({1, 3, 4, 5, 9, 10, 11} : Finset (Fin 15)))
    (h2 : x ∈ ({2, 3, 4, 5, 12, 13, 14} : Finset (Fin 15)) ↔
          y ∈ ({2, 3, 4, 5, 12, 13, 14} : Finset (Fin 15))) :
    (x ∈ ({3, 4, 5} : Finset (Fin 15)) ∧ y ∈ ({3, 4, 5} : Finset (Fin 15))) ∨
    (x ∈ ({0, 6, 7, 8} : Finset (Fin 15)) ∧ y ∈ ({0, 6, 7, 8} : Finset (Fin 15))) ∨
    (x ∈ ({1, 9, 10, 11} : Finset (Fin 15)) ∧ y ∈ ({1, 9, 10, 11} : Finset (Fin 15))) ∨
    (x ∈ ({2, 12, 13, 14} : Finset (Fin 15)) ∧ y ∈ ({2, 12, 13, 14} : Finset (Fin 15))) := by
  revert x y h0 h1 h2; decide

/-- Every `GQ(2, 2)` is isomorphic to the canonical `15`-line model `stdGQ22Lines`. -/
private theorem nonempty_iso_stdGQ22 {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [hQ : IsGeneralizedQuadrangle blocks 2 2] :
    Nonempty (BlockIncidence.Iso blocks stdGQ22Lines) := by
  classical
  have : Finite P := finite_points (blocks := blocks) (s := 2) (t := 2)
  cases nonempty_fintype P
  obtain ⟨l_init, _⟩ := hQ.lines_nonempty
  obtain ⟨p₀, _⟩ := Finset.card_pos.mp (by rw [hQ.card_lines l_init]; omega)
  have hpencil_gt : 1 < (pointPencil blocks p₀).card := by rw [hQ.card_pointPencil p₀]; omega
  obtain ⟨l₀, hl₀, l₁, hl₁, hl01⟩ := Finset.one_lt_card.mp hpencil_gt
  rw [mem_pointPencil] at hl₀ hl₁
  obtain ⟨l₂, hl₂, hl20, hl21, _⟩ := exists_third_line_at_point hl₀ hl₁ hl01
  let l : Fin 3 → L := ![l₀, l₁, l₂]
  have hl_mem : ∀ i : Fin 3, p₀ ∈ blocks (l i) := fun i ↦ by fin_cases i <;> assumption
  have hl_inj : Function.Injective l := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [l, Ne.symm]
  have hnc_pos : 0 < (Finset.univ.filter fun x : P ↦ ¬ Collinear blocks p₀ x).card := by
    rw [PaperLib.IsGeneralizedQuadrangle.card_not_collinear_eq (blocks := blocks) (s := 2) (t := 2)
      p₀]
    omega
  obtain ⟨q, hq_filt⟩ := Finset.card_pos.mp hnc_pos
  have hp₀q : ¬ Collinear blocks p₀ q := (Finset.mem_filter.mp hq_filt).2
  have hq_not_l : ∀ i : Fin 3, q ∉ blocks (l i) := fun i h ↦ hp₀q ⟨l i, hl_mem i, h⟩
  let a : Fin 3 → P := fun i ↦ (hQ.existsUnique_collinear_on_line q (l i) (hq_not_l i)).choose
  have ha_l : ∀ i : Fin 3, a i ∈ blocks (l i) := fun i ↦
    (hQ.existsUnique_collinear_on_line q (l i) (hq_not_l i)).choose_spec.1.1
  have ha_col_q : ∀ i : Fin 3, Collinear blocks q (a i) := fun i ↦
    (hQ.existsUnique_collinear_on_line q (l i) (hq_not_l i)).choose_spec.1.2
  have ha_ne_p₀ : ∀ i : Fin 3, a i ≠ p₀ := fun i h ↦ hp₀q (h ▸ ha_col_q i).symm
  have ha_ne_q : ∀ i : Fin 3, a i ≠ q := fun i h ↦ hq_not_l i (h ▸ ha_l i)
  choose b hb_l hb_ne_p₀ hb_ne_a hl_eq using fun i : Fin 3 ↦
    exists_third_point_on_line (hQ.card_lines (l i)) (hl_mem i) (ha_l i) (ha_ne_p₀ i).symm
  choose m hqm ham using fun i : Fin 3 ↦ ha_col_q i
  choose c hc_m hc_ne_q hc_ne_a hm_eq using fun i : Fin 3 ↦
    exists_third_point_on_line (hQ.card_lines (m i)) (hqm i) (ham i) (ha_ne_q i).symm
  have hb_not_col_q : ∀ i : Fin 3, ¬ Collinear blocks (b i) q := fun i h ↦
    hb_ne_a i ((hQ.existsUnique_collinear_on_line q (l i) (hq_not_l i)).unique
      ⟨hb_l i, h.symm⟩ ⟨ha_l i, ha_col_q i⟩)
  have hc_not_col_p₀ : ∀ i : Fin 3, ¬ Collinear blocks (c i) p₀ := fun i h ↦ by
    have hcl := mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      (ha_ne_p₀ i) (ha_l i) (hl_mem i) ⟨m i, hc_m i, ham i⟩ h
    exact hq_not_l i ((line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      (hc_ne_a i) (hc_m i) (ham i) hcl (ha_l i)) ▸ hqm i)
  have ha_not_col_a : ∀ {i j : Fin 3}, i ≠ j → ¬ Collinear blocks (a i) (a j) := fun hij hcol ↦
    hij (hl_inj (line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      (ha_ne_p₀ _) (ha_l _) (hl_mem _)
      (mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
        (ha_ne_p₀ _) (ha_l _) (hl_mem _) hcol ⟨l _, ha_l _, hl_mem _⟩) (hl_mem _)))
  have hb_not_col_b : ∀ {i j : Fin 3}, i ≠ j → ¬ Collinear blocks (b i) (b j) := fun hij hcol ↦
    hij (hl_inj (line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      (hb_ne_p₀ _) (hb_l _) (hl_mem _)
      (mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
        (hb_ne_p₀ _) (hb_l _) (hl_mem _) hcol ⟨l _, hb_l _, hl_mem _⟩) (hl_mem _)))
  have hc_not_col_a : ∀ {i j : Fin 3}, i ≠ j → ¬ Collinear blocks (c i) (a j) := fun hij hcol ↦ by
    have hc_mj := mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      (ha_ne_q _) (ham _) (hqm _) hcol ⟨m _, hc_m _, hqm _⟩
    exact ha_not_col_a hij ⟨m _, (line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      (hc_ne_q _) (hc_m _) (hqm _) hc_mj (hqm _)) ▸ ham _, ham _⟩
  have hc_col_b : ∀ {i j : Fin 3}, i ≠ j → Collinear blocks (c i) (b j) := fun {i j} hij ↦ by
    obtain ⟨y, ⟨hyl, hcy⟩, _⟩ := hQ.existsUnique_collinear_on_line (c i) (l j)
      (fun h ↦ hc_not_col_p₀ i ⟨l j, h, hl_mem j⟩)
    rw [hl_eq j, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyl
    rcases hyl with rfl | rfl | rfl
    · exact absurd hcy (hc_not_col_p₀ i)
    · exact absurd hcy (hc_not_col_a hij)
    · exact hcy
  obtain ⟨n₀, ha0_n₀, hn₀_ne_l0, hn₀_ne_m0, _⟩ :=
    exists_third_line_at_point (ha_l 0) (ham 0) (fun h ↦ hq_not_l 0 (h ▸ hqm 0))
  have ha1_not_n₀ : a 1 ∉ blocks n₀ := fun h ↦
    ha_not_col_a (by decide : (1 : Fin 3) ≠ 0) ⟨n₀, h, ha0_n₀⟩
  let q' : P := (hQ.existsUnique_collinear_on_line (a 1) n₀ ha1_not_n₀).choose
  have hq'_n₀ : q' ∈ blocks n₀ :=
    (hQ.existsUnique_collinear_on_line (a 1) n₀ ha1_not_n₀).choose_spec.1.1
  have hq'_col_a1 : Collinear blocks (a 1) q' :=
    (hQ.existsUnique_collinear_on_line (a 1) n₀ ha1_not_n₀).choose_spec.1.2
  have hq'_ne_a0 : q' ≠ a 0 := fun h ↦ ha_not_col_a (by decide : (1 : Fin 3) ≠ 0) (h ▸ hq'_col_a1)
  have hq'_not_l0 : q' ∉ blocks (l 0) := fun h ↦
    hn₀_ne_l0 (line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      hq'_ne_a0 hq'_n₀ ha0_n₀ h (ha_l 0))
  have hq'_not_m0 : q' ∉ blocks (m 0) := fun h ↦
    hn₀_ne_m0 (line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      hq'_ne_a0 hq'_n₀ ha0_n₀ h (ham 0))
  have hq'_not_col_p₀ : ¬ Collinear blocks q' p₀ := fun h ↦
    hq'_not_l0 (mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      (ha_ne_p₀ 0) (ha_l 0) (hl_mem 0) ⟨n₀, hq'_n₀, ha0_n₀⟩ h)
  have hq'_not_col_q : ¬ Collinear blocks q' q := fun h ↦
    hq'_not_m0 (mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      (ha_ne_q 0) (ham 0) (hqm 0) ⟨n₀, hq'_n₀, ha0_n₀⟩ h)
  have hq'_not_col_b0 : ¬ Collinear blocks q' (b 0) := fun h ↦
    hq'_not_l0 (mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      (hb_ne_a 0).symm (ha_l 0) (hb_l 0) ⟨n₀, hq'_n₀, ha0_n₀⟩ h)
  have hq'_not_col_b1 : ¬ Collinear blocks q' (b 1) := fun h ↦
    hq'_not_col_p₀ ⟨l 1, mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      (hb_ne_a 1).symm (ha_l 1) (hb_l 1) hq'_col_a1.symm h, hl_mem 1⟩
  have hq'_col_a2 : Collinear blocks q' (a 2) := by
    have hq'_not_m2 : q' ∉ blocks (m 2) := fun h ↦ hq'_not_col_q ⟨m 2, h, hqm 2⟩
    obtain ⟨k20, hc2_k20, hb0_k20⟩ := hc_col_b (by decide : (2 : Fin 3) ≠ 0)
    obtain ⟨k21, hc2_k21, hb1_k21⟩ := hc_col_b (by decide : (2 : Fin 3) ≠ 1)
    have hk20_ne : k20 ≠ m 2 := fun h ↦ hb_not_col_q 0 ⟨m 2, h ▸ hb0_k20, hqm 2⟩
    have hk21_ne : k21 ≠ m 2 := fun h ↦ hb_not_col_q 1 ⟨m 2, h ▸ hb1_k21, hqm 2⟩
    have hk21_ne20 : k21 ≠ k20 := fun h ↦
      hb_not_col_b (by decide : (1 : Fin 3) ≠ 0) ⟨k20, h ▸ hb1_k21, hb0_k20⟩
    have hpencil_c2 : ({m 2, k20, k21} : Finset L) = pointPencil blocks (c 2) :=
      Finset.eq_of_subset_of_card_le
        (fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rw [mem_pointPencil]
          rcases hr with rfl | rfl | rfl
          · exact hc_m 2
          · exact hc2_k20
          · exact hc2_k21)
        (by rw [hQ.card_pointPencil (c 2),
          Finset.card_insert_of_notMem (by simp [hk20_ne.symm, hk21_ne.symm]),
          Finset.card_insert_of_notMem (by simp [hk21_ne20.symm]), Finset.card_singleton])
    have hq'_not_col_c2 : ¬ Collinear blocks q' (c 2) := fun ⟨r, hq'r, hc2r⟩ ↦ by
      have hr_in : r ∈ ({m 2, k20, k21} : Finset L) :=
        hpencil_c2 ▸ (mem_pointPencil blocks).mpr hc2r
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
      rcases hr_in with rfl | rfl | rfl
      · exact hq'_not_m2 hq'r
      · exact hq'_not_col_b0 ⟨r, hq'r, hb0_k20⟩
      · exact hq'_not_col_b1 ⟨r, hq'r, hb1_k21⟩
    obtain ⟨y, ⟨hym2, hq'y⟩, _⟩ := hQ.existsUnique_collinear_on_line q' (m 2) hq'_not_m2
    rw [hm_eq 2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hym2
    rcases hym2 with rfl | rfl | rfl
    · exact absurd hq'y hq'_not_col_q
    · exact hq'y
    · exact absurd hq'y hq'_not_col_c2
  have hq'_col_a : ∀ i : Fin 3, Collinear blocks q' (a i) := fun i ↦ by
    fin_cases i
    · exact ⟨n₀, hq'_n₀, ha0_n₀⟩
    · exact hq'_col_a1.symm
    · exact hq'_col_a2
  have ha_ne_q' : ∀ i : Fin 3, a i ≠ q' := fun i h ↦ hq'_not_col_p₀ (h ▸ ⟨l i, ha_l i, hl_mem i⟩)
  choose n hq'n han using fun i : Fin 3 ↦ hq'_col_a i
  choose d hd_n hd_ne_q' hd_ne_a hn_eq using fun i : Fin 3 ↦
    exists_third_point_on_line (hQ.card_lines (n i)) (hq'n i) (han i) (ha_ne_q' i).symm
  have hq'_not_l : ∀ i : Fin 3, q' ∉ blocks (l i) := fun i h ↦ hq'_not_col_p₀ ⟨l i, h, hl_mem i⟩
  have hq'_not_m : ∀ i : Fin 3, q' ∉ blocks (m i) := fun i h ↦ hq'_not_col_q ⟨m i, h, hqm i⟩
  have hq_not_n : ∀ i : Fin 3, q ∉ blocks (n i) := fun i h ↦ hq'_not_col_q ⟨n i, hq'n i, h⟩
  have hb_not_col_q' : ∀ i : Fin 3, ¬ Collinear blocks (b i) q' := fun i h ↦
    hb_ne_a i ((hQ.existsUnique_collinear_on_line q' (l i) (hq'_not_l i)).unique
      ⟨hb_l i, h.symm⟩ ⟨ha_l i, hq'_col_a i⟩)
  have hc_not_col_q' : ∀ i : Fin 3, ¬ Collinear blocks (c i) q' := fun i h ↦
    hc_ne_a i ((hQ.existsUnique_collinear_on_line q' (m i) (hq'_not_m i)).unique
      ⟨hc_m i, h.symm⟩ ⟨ham i, hq'_col_a i⟩)
  have hd_not_col_p₀ : ∀ i : Fin 3, ¬ Collinear blocks (d i) p₀ := fun i h ↦ by
    have hdl := mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      (ha_ne_p₀ i) (ha_l i) (hl_mem i) ⟨n i, hd_n i, han i⟩ h
    exact hq'_not_l i ((line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      (hd_ne_a i) (hd_n i) (han i) hdl (ha_l i)) ▸ hq'n i)
  have hd_not_col_q : ∀ i : Fin 3, ¬ Collinear blocks (d i) q := fun i h ↦
    hd_ne_a i ((hQ.existsUnique_collinear_on_line q (n i) (hq_not_n i)).unique
      ⟨hd_n i, h.symm⟩ ⟨han i, ha_col_q i⟩)
  have hd_not_col_a : ∀ {i j : Fin 3}, i ≠ j → ¬ Collinear blocks (d i) (a j) := fun hij hcol ↦ by
    have hd_nj := mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      (ha_ne_q' _) (han _) (hq'n _) hcol ⟨n _, hd_n _, hq'n _⟩
    exact ha_not_col_a hij ⟨n _, (line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      (hd_ne_q' _) (hd_n _) (hq'n _) hd_nj (hq'n _)) ▸ han _, han _⟩
  have hcb_line : ∀ {i j r : Fin 3}, i ≠ j → r ≠ i → r ≠ j →
      ∃ k : L, blocks k = {c i, b j, d r} := fun {i j r} hij hri hrj ↦ by
    obtain ⟨k, hck, hbk⟩ := hc_col_b hij
    have hcb_ne : c i ≠ b j := fun h ↦ hc_not_col_p₀ i (h ▸ ⟨l j, hb_l j, hl_mem j⟩)
    have hdr_col_bj : Collinear blocks (d r) (b j) := by
      obtain ⟨y, ⟨hyl, hdy⟩, _⟩ := hQ.existsUnique_collinear_on_line (d r) (l j)
        (fun h ↦ hd_not_col_p₀ r ⟨l j, h, hl_mem j⟩)
      rw [hl_eq j, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyl
      rcases hyl with rfl | rfl | rfl
      · exact absurd hdy (hd_not_col_p₀ r)
      · exact absurd hdy (hd_not_col_a hrj)
      · exact hdy
    have hdr_col_ci : Collinear blocks (d r) (c i) := by
      obtain ⟨y, ⟨hym, hdy⟩, _⟩ := hQ.existsUnique_collinear_on_line (d r) (m i)
        (fun h ↦ hd_not_col_q r ⟨m i, h, hqm i⟩)
      rw [hm_eq i, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hym
      rcases hym with rfl | rfl | rfl
      · exact absurd hdy (hd_not_col_q r)
      · exact absurd hdy (hd_not_col_a hri)
      · exact hdy
    have hdr_k := mem_line_of_collinear_of_collinear (blocks := blocks) (s := 2) (t := 2)
      hcb_ne hck hbk hdr_col_ci hdr_col_bj
    have hdr_ne_ci : d r ≠ c i := fun h ↦ hd_not_col_q r (h ▸ ⟨m i, hc_m i, hqm i⟩)
    have hdr_ne_bj : d r ≠ b j := fun h ↦ hd_not_col_p₀ r (h ▸ ⟨l j, hb_l j, hl_mem j⟩)
    refine ⟨k, (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      (by rw [hQ.card_lines k, Finset.card_insert_of_notMem (by simp [hcb_ne, hdr_ne_ci.symm]),
        Finset.card_insert_of_notMem (by simp [hdr_ne_bj.symm]), Finset.card_singleton])).symm⟩
  obtain ⟨k01, hk01⟩ := hcb_line (i := 0) (j := 1) (r := 2) (by decide) (by decide) (by decide)
  obtain ⟨k02, hk02⟩ := hcb_line (i := 0) (j := 2) (r := 1) (by decide) (by decide) (by decide)
  obtain ⟨k10, hk10⟩ := hcb_line (i := 1) (j := 0) (r := 2) (by decide) (by decide) (by decide)
  obtain ⟨k12, hk12⟩ := hcb_line (i := 1) (j := 2) (r := 0) (by decide) (by decide) (by decide)
  obtain ⟨k20, hk20⟩ := hcb_line (i := 2) (j := 0) (r := 1) (by decide) (by decide) (by decide)
  obtain ⟨k21, hk21⟩ := hcb_line (i := 2) (j := 1) (r := 0) (by decide) (by decide) (by decide)
  let pt : Fin 15 → P
    | 0  => p₀  | 1  => q   | 2  => q'
    | 3  => a 0 | 4  => a 1 | 5  => a 2
    | 6  => b 0 | 7  => b 1 | 8  => b 2
    | 9  => c 0 | 10 => c 1 | 11 => c 2
    | 12 => d 0 | 13 => d 1 | 14 => d 2
  have hpt0 : ∀ x : Fin 15,
      Collinear blocks (pt x) p₀ ↔ x ∈ ({0, 3, 4, 5, 6, 7, 8} : Finset (Fin 15)) := by
    intro x; fin_cases x
    · exact iff_of_true ⟨l 0, hl_mem 0, hl_mem 0⟩ (by decide)
    · exact iff_of_false (fun h ↦ hp₀q h.symm) (by decide)
    · exact iff_of_false hq'_not_col_p₀ (by decide)
    · exact iff_of_true ⟨l 0, ha_l 0, hl_mem 0⟩ (by decide)
    · exact iff_of_true ⟨l 1, ha_l 1, hl_mem 1⟩ (by decide)
    · exact iff_of_true ⟨l 2, ha_l 2, hl_mem 2⟩ (by decide)
    · exact iff_of_true ⟨l 0, hb_l 0, hl_mem 0⟩ (by decide)
    · exact iff_of_true ⟨l 1, hb_l 1, hl_mem 1⟩ (by decide)
    · exact iff_of_true ⟨l 2, hb_l 2, hl_mem 2⟩ (by decide)
    · exact iff_of_false (hc_not_col_p₀ 0) (by decide)
    · exact iff_of_false (hc_not_col_p₀ 1) (by decide)
    · exact iff_of_false (hc_not_col_p₀ 2) (by decide)
    · exact iff_of_false (hd_not_col_p₀ 0) (by decide)
    · exact iff_of_false (hd_not_col_p₀ 1) (by decide)
    · exact iff_of_false (hd_not_col_p₀ 2) (by decide)
  have hpt1 : ∀ x : Fin 15,
      Collinear blocks (pt x) q ↔ x ∈ ({1, 3, 4, 5, 9, 10, 11} : Finset (Fin 15)) := by
    intro x; fin_cases x
    · exact iff_of_false hp₀q (by decide)
    · exact iff_of_true ⟨m 0, hqm 0, hqm 0⟩ (by decide)
    · exact iff_of_false hq'_not_col_q (by decide)
    · exact iff_of_true (ha_col_q 0).symm (by decide)
    · exact iff_of_true (ha_col_q 1).symm (by decide)
    · exact iff_of_true (ha_col_q 2).symm (by decide)
    · exact iff_of_false (hb_not_col_q 0) (by decide)
    · exact iff_of_false (hb_not_col_q 1) (by decide)
    · exact iff_of_false (hb_not_col_q 2) (by decide)
    · exact iff_of_true ⟨m 0, hc_m 0, hqm 0⟩ (by decide)
    · exact iff_of_true ⟨m 1, hc_m 1, hqm 1⟩ (by decide)
    · exact iff_of_true ⟨m 2, hc_m 2, hqm 2⟩ (by decide)
    · exact iff_of_false (hd_not_col_q 0) (by decide)
    · exact iff_of_false (hd_not_col_q 1) (by decide)
    · exact iff_of_false (hd_not_col_q 2) (by decide)
  have hpt2 : ∀ x : Fin 15,
      Collinear blocks (pt x) q' ↔ x ∈ ({2, 3, 4, 5, 12, 13, 14} : Finset (Fin 15)) := by
    intro x; fin_cases x
    · exact iff_of_false (fun h ↦ hq'_not_col_p₀ h.symm) (by decide)
    · exact iff_of_false (fun h ↦ hq'_not_col_q h.symm) (by decide)
    · exact iff_of_true ⟨n 0, hq'n 0, hq'n 0⟩ (by decide)
    · exact iff_of_true (hq'_col_a 0).symm (by decide)
    · exact iff_of_true (hq'_col_a 1).symm (by decide)
    · exact iff_of_true (hq'_col_a 2).symm (by decide)
    · exact iff_of_false (hb_not_col_q' 0) (by decide)
    · exact iff_of_false (hb_not_col_q' 1) (by decide)
    · exact iff_of_false (hb_not_col_q' 2) (by decide)
    · exact iff_of_false (hc_not_col_q' 0) (by decide)
    · exact iff_of_false (hc_not_col_q' 1) (by decide)
    · exact iff_of_false (hc_not_col_q' 2) (by decide)
    · exact iff_of_true ⟨n 0, hd_n 0, hq'n 0⟩ (by decide)
    · exact iff_of_true ⟨n 1, hd_n 1, hq'n 1⟩ (by decide)
    · exact iff_of_true ⟨n 2, hd_n 2, hq'n 2⟩ (by decide)
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    by_contra hne; exact ha_not_col_a hne ⟨l j, hij ▸ ha_l j, ha_l j⟩
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    by_contra hne; exact hb_not_col_b hne ⟨l j, hij ▸ hb_l j, hb_l j⟩
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    by_contra hne
    exact ha_not_col_a hne ⟨m j, (line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      (hc_ne_q i) (hc_m i) (hqm i) (hij ▸ hc_m j) (hqm j)) ▸ ham i, ham j⟩
  have hd_inj : Function.Injective d := fun i j hij ↦ by
    by_contra hne
    exact ha_not_col_a hne ⟨n j, (line_eq_of_mem (blocks := blocks) (s := 2) (t := 2)
      (hd_ne_q' i) (hd_n i) (hq'n i) (hij ▸ hd_n j) (hq'n j)) ▸ han i, han j⟩
  have hpt_inj : Function.Injective pt := fun x y hxy ↦ by
    have h0 := (hpt0 x).symm.trans (hxy ▸ hpt0 y)
    have h1 := (hpt1 x).symm.trans (hxy ▸ hpt1 y)
    have h2 := (hpt2 x).symm.trans (hxy ▸ hpt2 y)
    rcases fin15_same_group h0 h1 h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | rfl | exact absurd (ha_inj hxy) (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hxy.symm (hb_ne_p₀ _) | exact absurd hxy (hb_ne_p₀ _) |
          exact absurd (hb_inj hxy) (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hxy.symm (hc_ne_q _) | exact absurd hxy (hc_ne_q _) |
          exact absurd (hc_inj hxy) (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hxy.symm (hd_ne_q' _) | exact absurd hxy (hd_ne_q' _) |
          exact absurd (hd_inj hxy) (by decide)
  let ln : Fin 15 → L
    | 0  => l 0 | 1  => l 1 | 2  => l 2 | 3  => m 0 | 4  => m 1
    | 5  => m 2 | 6  => n 0 | 7  => n 1 | 8  => n 2 | 9  => k01
    | 10 => k02 | 11 => k10 | 12 => k12 | 13 => k20 | 14 => k21
  have hln_blocks : ∀ s : Fin 15, blocks (ln s) = (stdGQ22Lines s).image pt := fun s ↦ by
    fin_cases s <;> simp [ln, stdGQ22Lines, pt, hl_eq, hm_eq, hn_eq, hk01, hk02, hk10, hk12,
      hk20, hk21]
  have hln_inj : Function.Injective ln := fun s t hst ↦
    stdGQ22Lines_injective
      (Finset.image_injective hpt_inj (by rw [← hln_blocks s, ← hln_blocks t, hst]))
  let eP : Fin 15 ≃ P := Equiv.ofBijective pt ((Fintype.bijective_iff_injective_and_card pt).mpr
    ⟨hpt_inj, by rw [Fintype.card_fin, card_points_eq (blocks := blocks) (s := 2) (t := 2)]⟩)
  let eL : Fin 15 ≃ L := Equiv.ofBijective ln ((Fintype.bijective_iff_injective_and_card ln).mpr
    ⟨hln_inj, by rw [Fintype.card_fin, card_lines_eq (blocks := blocks) (s := 2) (t := 2)]⟩)
  refine ⟨(Iso.mkOfEquivs eP eL fun x s ↦ ?_).symm⟩
  change pt x ∈ blocks (ln s) ↔ x ∈ stdGQ22Lines s
  rw [hln_blocks s, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hpt_inj hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Uniqueness of `GQ(2, 2)` (Payne–Thas): every generalized quadrangle of order `(2, 2)` is
isomorphic to the symplectic generalized quadrangle `W(2)`. -/
theorem nonempty_iso_symplecticW2 {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [IsGeneralizedQuadrangle blocks 2 2] :
    Nonempty (BlockIncidence.Iso blocks symplecticW2Lines) := by
  obtain ⟨e₁⟩ := nonempty_iso_stdGQ22 (blocks := blocks)
  obtain ⟨e₂⟩ := nonempty_iso_stdGQ22 (blocks := symplecticW2Lines)
  exact ⟨e₁.trans e₂.symm⟩

/-- Every generalized quadrangle of order `(2, 2)` is isomorphic to the parabolic quadric
`Q(4, 2)`. -/
theorem nonempty_iso_parabolicQ42 {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [IsGeneralizedQuadrangle blocks 2 2] :
    Nonempty (BlockIncidence.Iso blocks parabolicQ42Lines) := by
  obtain ⟨e⟩ := nonempty_iso_symplecticW2 (blocks := blocks)
  exact ⟨e.trans parabolicQ42IsoSymplecticW2.symm⟩

/-- Any two generalized quadrangles of order `(2, 2)` are isomorphic. -/
theorem nonempty_iso_of_two_two {P₁ L₁ P₂ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    [IsGeneralizedQuadrangle blocks₁ 2 2] [IsGeneralizedQuadrangle blocks₂ 2 2] :
    Nonempty (BlockIncidence.Iso blocks₁ blocks₂) := by
  obtain ⟨e₁⟩ := nonempty_iso_symplecticW2 (blocks := blocks₁)
  obtain ⟨e₂⟩ := nonempty_iso_symplecticW2 (blocks := blocks₂)
  exact ⟨e₁.trans e₂.symm⟩

/-- Every generalized quadrangle of order `(2, 2)` admits an ovoid. -/
theorem exists_isOvoid_of_two_two {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [IsGeneralizedQuadrangle blocks 2 2] :
    ∃ O : Finset P, IsOvoid blocks O := by
  obtain ⟨e⟩ := nonempty_iso_symplecticW2 (blocks := blocks)
  exact ⟨(symplecticW2Ovoid 0).map e.symm.pointEquiv.toEmbedding,
    (Iso.isOvoid_map_iff e.symm (symplecticW2Ovoid 0)).mpr (isOvoid_symplecticW2Ovoid 0)⟩

/-- Every generalized quadrangle of order `(2, 2)` admits a spread. -/
theorem exists_isSpread_of_two_two {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [IsGeneralizedQuadrangle blocks 2 2] :
    ∃ S : Finset L, IsSpread blocks S := by
  obtain ⟨e⟩ := nonempty_iso_symplecticW2 (blocks := blocks)
  exact ⟨(symplecticW2Ovoid 0).map (Iso.blockEquiv e.symm).toEmbedding,
    (Iso.isSpread_map_iff e.symm (symplecticW2Ovoid 0)).mpr isSpread_symplecticW2Ovoid_zero⟩

/-- Every generalized quadrangle of order `(2, 2)` contains a `3 × 3` grid. -/
theorem exists_isThreeByThreeGrid_of_two_two {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [IsGeneralizedQuadrangle blocks 2 2] :
    ∃ T : Finset P, IsThreeByThreeGrid blocks T := by
  obtain ⟨e⟩ := nonempty_iso_parabolicQ42 (blocks := blocks)
  obtain ⟨T, hT⟩ := exists_isThreeByThreeGrid_parabolicQ42
  exact ⟨T.map e.symm.pointEquiv.toEmbedding,
    (Iso.isThreeByThreeGrid_map_iff e.symm T).mpr hT⟩

/-- Every generalized quadrangle of order `(2, 2)` is self-dual. -/
theorem nonempty_duality_of_two_two {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [IsGeneralizedQuadrangle blocks 2 2] :
    Nonempty (BlockIncidence.Duality blocks) := by
  obtain ⟨e⟩ := nonempty_iso_symplecticW2 (blocks := blocks)
  refine ⟨Duality.mkOfEquivs
    (e.pointEquiv.trans ((Duality.pointToLine symplecticW2Duality).trans (Iso.blockEquiv e).symm))
    ((Iso.blockEquiv e).trans ((Duality.lineToPoint symplecticW2Duality).trans e.pointEquiv.symm))
    fun x l ↦ ?_⟩
  simp only [Equiv.trans_apply, symplecticW2Duality_pointToLine_apply,
    symplecticW2Duality_lineToPoint_apply]
  have h1 := Iso.mem_blocks_iff e x l
  have h2 := Duality.mem_blocks_iff symplecticW2Duality (e.pointEquiv x) (Iso.blockEquiv e l)
  simp only [symplecticW2Duality_pointToLine_apply, symplecticW2Duality_lineToPoint_apply] at h2
  have h3 := Iso.mem_blocks_symm_iff e (Iso.blockEquiv e l)
    ((Iso.blockEquiv e).symm (e.pointEquiv x))
  rw [Equiv.apply_symm_apply] at h3
  exact h1.symm.trans (h2.trans h3.symm)

end IsGeneralizedQuadrangle
