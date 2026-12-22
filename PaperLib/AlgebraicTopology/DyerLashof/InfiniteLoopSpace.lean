module

public import PaperLib.AlgebraicTopology.Spectra.SequentialSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient

/-!
# Reduced Suspension, Pointed Spheres, and the Infinite Loop Space $QS^0$

Constructs the forgetful functor $U \colon \mathsf{Top}_* \to \mathsf{Top}$, the reduced suspension
$\Sigma X$ of a pointed topological space $X$ with its loop-space adjunction curry, the pointed
Euclidean spheres $(S^n, e_n)$ and their explicit reduced suspension homeomorphisms
$\Sigma(S^n, e_n) \xrightarrow{\sim} S^{n+1}$, the topological sphere sequential spectrum
$\mathbb{S} = ((S^n, e_n), \tilde{\sigma}_n)_{n \ge 0}$, the zero-th infinite loop space
$\Omega^\infty E = \mathrm{colim}_{n \in \mathbb{N}}\, U(\Omega^n E_n)$ of any topological
sequential spectrum $E$, and $QS^0 = \Omega^\infty \mathbb{S} = \mathrm{colim}_{n \in \mathbb{N}}\,
\Omega^n S^n$ with its canonical stage maps and distinguished component points $[0]_{\mathrm{pt}}$
and $[1]_{\mathrm{pt}}$.

## Main declarations

- `TauCeti.BasedTopologicalSpace.forgetToTopCat`,
  `TauCeti.BasedTopologicalSpace.IsCollapsed`,
  `TauCeti.BasedTopologicalSpace.reducedSuspensionSetoid`,
  `TauCeti.BasedTopologicalSpace.ReducedSuspension`,
  `TauCeti.BasedTopologicalSpace.ReducedSuspension.mk`,
  `TauCeti.BasedTopologicalSpace.ReducedSuspension.desc`,
  `TauCeti.BasedTopologicalSpace.ReducedSuspension.curry`: forgetful functor, reduced suspension,
  and loop-suspension curry.
- `TauCeti.BasedTopologicalSpace.pointedSphere`,
  `TauCeti.BasedTopologicalSpace.spherePinchMap`,
  `TauCeti.BasedTopologicalSpace.sphereReducedSuspensionPinch`,
  `TauCeti.BasedTopologicalSpace.sphereReducedSuspensionHomeomorph`,
  `TauCeti.BasedTopologicalSpace.sphereAdjointStructureMap`: pointed Euclidean spheres, explicit
  reduced suspension homeomorphism $\Sigma S^n \simeq_{\mathrm{top}} S^{n+1}$, and adjoint bonding
  maps.
- `TauCeti.TopSequentialSpectrum.zeroSpaceDiagram`,
  `TauCeti.TopSequentialSpectrum.omegaInfty`,
  `TauCeti.TopSequentialSpectrum.omegaInftyStage`,
  `AlgebraicTopology.sphereSequentialSpectrum`, `AlgebraicTopology.QSZero`,
  `AlgebraicTopology.qsZeroStage`, `AlgebraicTopology.qsZeroPointZero`,
  `AlgebraicTopology.qsZeroPointOne`: sequential zero-th infinite loop space $\Omega^\infty E$ and
  $QS^0 = \mathrm{colim}_n\, \Omega^n S^n$.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped unitInterval

universe u

namespace TauCeti.BasedTopologicalSpace

/-- Forgetful functor $U \colon \mathsf{Top}_* \to \mathsf{Top}$ sending `(X, x₀)` to
`TopCat.of X.carrier`. -/
@[expose] def forgetToTopCat : BasedTopologicalSpace.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of X.carrier
  map f := TopCat.ofHom f.toContinuousMap
  map_id X := by ext x; simp [id_eq_hom_id]
  map_comp f g := by ext x; simp [comp_eq_hom_comp]

/-- Boundary and basepoint collapse predicate on `I × X` for the reduced suspension $\Sigma X$. -/
@[expose] def IsCollapsed (X : BasedTopologicalSpace.{u}) (p : unitInterval × X.carrier) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.basepoint

/-- Equivalence relation on `I × X` collapsing `(I × {x₀}) ∪ ({0, 1} × X)` to a single point. -/
@[expose] def reducedSuspensionSetoid (X : BasedTopologicalSpace.{u}) :
    Setoid (unitInterval × X.carrier) where
  r p q := p = q ∨ (IsCollapsed X p ∧ IsCollapsed X q)
  iseqv :=
    { refl _ := Or.inl rfl
      symm := by rintro _ _ (rfl | ⟨hp, hq⟩); exacts [Or.inl rfl, Or.inr ⟨hq, hp⟩]
      trans := by
        rintro p q r (hpq | ⟨hp, hq⟩) (hqr | ⟨hq', hr⟩)
        · exact hpq ▸ hqr ▸ Or.inl rfl
        · exact hpq ▸ Or.inr ⟨hq', hr⟩
        · exact hqr ▸ Or.inr ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hr⟩ }

/-- The reduced suspension $\Sigma X = (I \times X) / ((I \times \{x_0\}) \cup (\{0, 1\} \times X))$
of a based topological space $X$. -/
@[expose] def ReducedSuspension (X : BasedTopologicalSpace.{u}) : BasedTopologicalSpace.{u} where
  carrier := Quotient (reducedSuspensionSetoid X)
  basepoint := Quotient.mk (reducedSuspensionSetoid X) (0, X.basepoint)

namespace ReducedSuspension

/-- Quotient projection `I × X → Σ X`. -/
@[expose] def mk (X : BasedTopologicalSpace.{u}) (p : unitInterval × X.carrier) :
    (ReducedSuspension X).carrier :=
  Quotient.mk (reducedSuspensionSetoid X) p

/-- Continuity of `ReducedSuspension.mk X`. -/
theorem continuous_mk (X : BasedTopologicalSpace.{u}) : Continuous (mk X) :=
  continuous_quotient_mk'

/-- `mk X p` equals the basepoint of `ReducedSuspension X` iff `IsCollapsed X p` holds. -/
@[simp, grind =] theorem mk_eq_basepoint_iff {X : BasedTopologicalSpace.{u}}
    {p : unitInterval × X.carrier} :
    mk X p = (ReducedSuspension X).basepoint ↔ IsCollapsed X p := by
  change Quotient.mk (reducedSuspensionSetoid X) p =
    Quotient.mk (reducedSuspensionSetoid X) (0, X.basepoint) ↔ IsCollapsed X p
  rw [Quotient.eq]
  have h0 : IsCollapsed X (0, X.basepoint) := Or.inl rfl
  refine ⟨?_, fun hp ↦ Or.inr ⟨hp, h0⟩⟩
  rintro (rfl | ⟨hp, _⟩)
  · exact h0
  · exact hp

/-- If `X.carrier` is compact, then `(ReducedSuspension X).carrier` is compact. -/
instance instCompactSpace (X : BasedTopologicalSpace.{u}) [CompactSpace X.carrier] :
    CompactSpace (ReducedSuspension X).carrier :=
  Quotient.compactSpace

/-- Universal descent of a continuous map `f : C(I × X, Y)` collapsing `IsCollapsed X` to `Y`'s
basepoint into a based morphism `ReducedSuspension X ⟶ Y`. -/
@[expose] def desc {X Y : BasedTopologicalSpace.{u}} (f : C(unitInterval × X.carrier, Y.carrier))
    (hf : ∀ p, IsCollapsed X p → f p = Y.basepoint) :
    ReducedSuspension X ⟶ Y where
  toContinuousMap :=
    { toFun := Quotient.lift f fun p q hpq ↦ by
        rcases hpq with rfl | ⟨hp, hq⟩
        · rfl
        · rw [hf p hp, hf q hq]
      continuous_toFun := f.continuous.quotient_lift _ }
  map_basepoint := hf (0, X.basepoint) (Or.inl rfl)

/-- Evaluation of `ReducedSuspension.desc` on `ReducedSuspension.mk X p`. -/
@[simp, grind =] theorem desc_mk {X Y : BasedTopologicalSpace.{u}}
    (f : C(unitInterval × X.carrier, Y.carrier))
    (hf : ∀ p, IsCollapsed X p → f p = Y.basepoint) (p : unitInterval × X.carrier) :
    (desc f hf).toContinuousMap (mk X p) = f p := rfl

/-- Loop-suspension adjunction curry: turns a based morphism `Σ X ⟶ Y` into its adjoint based
morphism `X ⟶ Ω Y`. -/
@[expose] def curry {X Y : BasedTopologicalSpace.{u}} (g : ReducedSuspension X ⟶ Y) :
    X ⟶ PaperLib.BasedTopologicalSpace.loopFunctor.obj Y :=
  let H : C(X.carrier × unitInterval, Y.carrier) :=
    g.toContinuousMap.comp ⟨fun p ↦ mk X (p.2, p.1),
      (continuous_mk X).comp (continuous_snd.prodMk continuous_fst)⟩
  { toContinuousMap :=
      { toFun x :=
          { toContinuousMap := H.curry x
            source' := by
              change g.toContinuousMap (mk X (0, x)) = Y.basepoint
              rw [mk_eq_basepoint_iff.mpr (Or.inl rfl), g.map_basepoint]
            target' := by
              change g.toContinuousMap (mk X (1, x)) = Y.basepoint
              rw [mk_eq_basepoint_iff.mpr (Or.inr (Or.inl rfl)), g.map_basepoint] }
        continuous_toFun := continuous_induced_rng.2 H.curry.continuous }
    map_basepoint := Path.ext <| funext fun t ↦ by
      change g.toContinuousMap (mk X (t, X.basepoint)) = Y.basepoint
      rw [mk_eq_basepoint_iff.mpr (Or.inr (Or.inr rfl)), g.map_basepoint] }

/-- Pointwise evaluation of `ReducedSuspension.curry g` at `x : X.carrier` and `t : unitInterval`.
-/
@[grind =] theorem curry_apply {X Y : BasedTopologicalSpace.{u}}
    (g : ReducedSuspension X ⟶ Y) (x : X.carrier) (t : unitInterval) :
    (show Path Y.basepoint Y.basepoint from (curry g).toContinuousMap x) t =
      g.toContinuousMap (mk X (t, x)) := rfl

end ReducedSuspension

/-- The pointed Euclidean $n$-sphere $(S^n, e_n)$ in `BasedTopologicalSpace.{0}`, pointed at the
north pole `TauCeti.sphereNorthPole n`. -/
@[expose] def pointedSphere (n : ℕ) : BasedTopologicalSpace.{0} where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  basepoint := TauCeti.sphereNorthPole n

/-- Compactness of the unit Euclidean $n$-sphere `(pointedSphere n).carrier`. -/
instance instCompactSpacePointedSphere (n : ℕ) : CompactSpace (pointedSphere n).carrier :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-- Hausdorff property of `(pointedSphere n).carrier`. -/
instance instT2SpacePointedSphere (n : ℕ) : T2Space (pointedSphere n).carrier :=
  inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

private def spherePinchAux (n : ℕ) (t : unitInterval) (x : (pointedSphere n).carrier) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  let s := Real.sin (Real.pi * (t : ℝ))
  let c := Real.cos (Real.pi * (t : ℝ))
  let xLast := (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
  WithLp.toLp 2 <| Fin.snoc (α := fun _ ↦ ℝ)
    (Fin.snoc (α := fun _ ↦ ℝ)
      (fun k : Fin n ↦ s ^ 2 * (x.val : EuclideanSpace ℝ (Fin (n + 1))) k.castSucc)
      (s * c * Real.sqrt (2 * (1 - xLast))))
    (1 - s ^ 2 * (1 - xLast))

private lemma spherePinchAux_last (n : ℕ) (t : unitInterval) (x : (pointedSphere n).carrier) :
    spherePinchAux n t x (Fin.last (n + 1)) =
      1 - Real.sin (Real.pi * (t : ℝ)) ^ 2 *
        (1 - (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) := by
  simp [spherePinchAux]

private lemma spherePinchAux_castSucc_last (n : ℕ) (t : unitInterval)
    (x : (pointedSphere n).carrier) :
    spherePinchAux n t x (Fin.last n).castSucc =
      Real.sin (Real.pi * (t : ℝ)) * Real.cos (Real.pi * (t : ℝ)) *
        Real.sqrt (2 * (1 - (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))) := by
  simp [spherePinchAux]

private lemma spherePinchAux_castSucc_castSucc (n : ℕ) (t : unitInterval)
    (x : (pointedSphere n).carrier) (k : Fin n) :
    spherePinchAux n t x k.castSucc.castSucc =
      Real.sin (Real.pi * (t : ℝ)) ^ 2 *
        (x.val : EuclideanSpace ℝ (Fin (n + 1))) k.castSucc := by
  simp [spherePinchAux]

private lemma sphere_sum_sq_castSucc_add_last (m : ℕ) (x : (pointedSphere m).carrier) :
    (∑ k : Fin m, ((x.val : EuclideanSpace ℝ (Fin (m + 1))) k.castSucc) ^ 2) +
      ((x.val : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)) ^ 2 = 1 := by
  have hnorm : ‖(x.val : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp x.property
  have hsq := EuclideanSpace.real_norm_sq_eq (x.val : EuclideanSpace ℝ (Fin (m + 1)))
  rw [Fin.sum_univ_castSucc, hnorm] at hsq
  linarith

private lemma sphere_last_le_one (m : ℕ) (x : (pointedSphere m).carrier) :
    (x.val : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) ≤ 1 := by
  have hsum := sphere_sum_sq_castSucc_add_last m x
  have hnn : 0 ≤ ∑ k : Fin m, ((x.val : EuclideanSpace ℝ (Fin (m + 1))) k.castSucc) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma norm_spherePinchAux (n : ℕ) (t : unitInterval) (x : (pointedSphere n).carrier) :
    ‖spherePinchAux n t x‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [spherePinchAux_castSucc_castSucc, spherePinchAux_castSucc_last, spherePinchAux_last]
  have hsum := sphere_sum_sq_castSucc_add_last n x
  have hxle := sphere_last_le_one n x
  have hsqrt : Real.sqrt (2 * (1 - (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))) ^ 2 =
      2 * (1 - (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) :=
    Real.sq_sqrt (by linarith)
  have htrig := Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))
  have hfactor :
      (∑ k : Fin n,
        (Real.sin (Real.pi * (t : ℝ)) ^ 2 *
          (x.val : EuclideanSpace ℝ (Fin (n + 1))) k.castSucc) ^ 2) =
      Real.sin (Real.pi * (t : ℝ)) ^ 4 *
        ∑ k : Fin n, ((x.val : EuclideanSpace ℝ (Fin (n + 1))) k.castSucc) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor,
    show (∑ k : Fin n, ((x.val : EuclideanSpace ℝ (Fin (n + 1))) k.castSucc) ^ 2) =
      1 - ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2 by linarith]
  calc Real.sin (Real.pi * (t : ℝ)) ^ 4 *
          (1 - ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2) +
        (Real.sin (Real.pi * (t : ℝ)) * Real.cos (Real.pi * (t : ℝ)) *
          Real.sqrt (2 * (1 - (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)))) ^ 2 +
        (1 - Real.sin (Real.pi * (t : ℝ)) ^ 2 *
          (1 - (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))) ^ 2
      = Real.sin (Real.pi * (t : ℝ)) ^ 4 *
          (1 - ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2) +
        Real.sin (Real.pi * (t : ℝ)) ^ 2 * Real.cos (Real.pi * (t : ℝ)) ^ 2 *
          (Real.sqrt (2 * (1 - (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))) ^ 2) +
        (1 - Real.sin (Real.pi * (t : ℝ)) ^ 2 *
          (1 - (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))) ^ 2 := by ring
    _ = 1 := by
        rw [hsqrt, show Real.cos (Real.pi * (t : ℝ)) ^ 2 =
          1 - Real.sin (Real.pi * (t : ℝ)) ^ 2 by linarith [htrig]]
        ring

/-- Continuous cylinder pinch map $\rho_n \colon I \times S^n \to S^{n+1}$. -/
def spherePinchMap (n : ℕ) :
    C(unitInterval × (pointedSphere n).carrier, (pointedSphere (n + 1)).carrier) where
  toFun p := ⟨spherePinchAux n p.1 p.2,
    mem_sphere_zero_iff_norm.mpr (norm_spherePinchAux n p.1 p.2)⟩
  continuous_toFun := by
    let valSphere : (pointedSphere n).carrier → EuclideanSpace ℝ (Fin (n + 1)) := Subtype.val
    have hval : Continuous valSphere := continuous_subtypeVal
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    have hcLast : Continuous fun p : unitInterval × (pointedSphere n).carrier ↦
        valSphere p.2 (Fin.last n) :=
      (PiLp.continuous_apply 2 _ (Fin.last n)).comp (hval.comp continuous_snd)
    refine Continuous.finSnoc (Continuous.finSnoc (continuous_pi fun k ↦ ?_) ?_) ?_
    · have hck : Continuous fun p : unitInterval × (pointedSphere n).carrier ↦
          valSphere p.2 k.castSucc :=
        (PiLp.continuous_apply 2 _ k.castSucc).comp (hval.comp continuous_snd)
      fun_prop
    · fun_prop
    · fun_prop

private lemma sin_pi_mul_eq_zero_iff (t : unitInterval) :
    Real.sin (Real.pi * (t : ℝ)) = 0 ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · by_contra! hne
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 fun h ↦ hne.1 (Subtype.ext h.symm)
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun h ↦ hne.2 (Subtype.ext h)
    have hpos : 0 < Real.sin (Real.pi * (t : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
    linarith
  · rintro (rfl | rfl) <;> simp

private lemma spherePinchMap_eq_basepoint_iff (n : ℕ)
    (p : unitInterval × (pointedSphere n).carrier) :
    spherePinchMap n p = (pointedSphere (n + 1)).basepoint ↔
      IsCollapsed (pointedSphere n) p := by
  have hnorth := TauCeti.eq_sphereNorthPole_iff (n := n + 1) (y := spherePinchMap n p)
  refine hnorth.trans ?_
  change spherePinchAux n p.1 p.2 (Fin.last (n + 1)) = 1 ↔ _
  rw [spherePinchAux_last]
  let xLast := (p.2.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
  have hmul : 1 - Real.sin (Real.pi * (p.1 : ℝ)) ^ 2 * (1 - xLast) = 1 ↔
      Real.sin (Real.pi * (p.1 : ℝ)) = 0 ∨ xLast = 1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : Real.sin (Real.pi * (p.1 : ℝ)) ^ 2 * (1 - xLast) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hs | hx
      · exact Or.inl (sq_eq_zero_iff.mp hs)
      · exact Or.inr (by linarith)
    · rcases h with hs | hx
      · simp [hs]
      · have hx0 : 1 - xLast = 0 := by linarith
        simp [hx0]
  rw [hmul, sin_pi_mul_eq_zero_iff]
  have hx_iff : xLast = 1 ↔ p.2 = (pointedSphere n).basepoint :=
    (TauCeti.eq_sphereNorthPole_iff (n := n) (y := p.2)).symm
  rw [hx_iff]
  exact or_assoc

/-- Descended pointed suspension pinch morphism $\bar{\rho}_n \colon \Sigma(S^n, e_n) \to S^{n+1}$.
-/
def sphereReducedSuspensionPinch (n : ℕ) :
    ReducedSuspension (pointedSphere n) ⟶ pointedSphere (n + 1) :=
  ReducedSuspension.desc (spherePinchMap n) fun p hp ↦ (spherePinchMap_eq_basepoint_iff n p).mpr hp

private lemma sphereReducedSuspensionPinch_injective (n : ℕ) :
    Function.Injective (sphereReducedSuspensionPinch n).toContinuousMap := by
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun p₁ p₂ h ↦ ?_) hq
  have hp_eq : spherePinchMap n p₁ = spherePinchMap n p₂ := h
  by_cases hc₁ : IsCollapsed (pointedSphere n) p₁
  · have hb₁ := (spherePinchMap_eq_basepoint_iff n p₁).mpr hc₁
    have hc₂ := (spherePinchMap_eq_basepoint_iff n p₂).mp (hp_eq.symm.trans hb₁)
    exact ReducedSuspension.mk_eq_basepoint_iff.mpr hc₁ |>.trans
      (ReducedSuspension.mk_eq_basepoint_iff.mpr hc₂).symm
  · have hc₂ : ¬ IsCollapsed (pointedSphere n) p₂ := fun hc₂ ↦ hc₁ <|
      (spherePinchMap_eq_basepoint_iff n p₁).mp
        (hp_eq.trans ((spherePinchMap_eq_basepoint_iff n p₂).mpr hc₂))
    have hs1_ne : Real.sin (Real.pi * (p₁.1 : ℝ)) ≠ 0 :=
      mt (sin_pi_mul_eq_zero_iff p₁.1).mp fun ht ↦ hc₁ (or_assoc.mp (Or.inl ht))
    have hs1_nn : 0 ≤ Real.sin (Real.pi * (p₁.1 : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p₁.1.property.1)
        (by nlinarith [Real.pi_pos, p₁.1.property.2])
    have hs2_nn : 0 ≤ Real.sin (Real.pi * (p₂.1 : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p₂.1.property.1)
        (by nlinarith [Real.pi_pos, p₂.1.property.2])
    have hs1_pos : 0 < Real.sin (Real.pi * (p₁.1 : ℝ)) := lt_of_le_of_ne hs1_nn hs1_ne.symm
    have hx1_lt : (p₁.2.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) < 1 :=
      lt_of_le_of_ne (sphere_last_le_one n p₁.2) fun hx ↦
        hc₁ (Or.inr (Or.inr (TauCeti.eq_sphereNorthPole_iff.mpr hx)))
    have hcoord := fun i ↦
      congrArg (fun w : (pointedSphere (n + 1)).carrier ↦
        (w.val : EuclideanSpace ℝ (Fin (n + 2))) i) hp_eq
    have hz := hcoord (Fin.last (n + 1))
    have hy := hcoord (Fin.last n).castSucc
    change spherePinchAux n p₁.1 p₁.2 (Fin.last (n + 1)) =
      spherePinchAux n p₂.1 p₂.2 (Fin.last (n + 1)) at hz
    change spherePinchAux n p₁.1 p₁.2 (Fin.last n).castSucc =
      spherePinchAux n p₂.1 p₂.2 (Fin.last n).castSucc at hy
    rw [spherePinchAux_last, spherePinchAux_last] at hz
    rw [spherePinchAux_castSucc_last, spherePinchAux_castSucc_last] at hy
    let x1Last := (p₁.2.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
    let x2Last := (p₂.2.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
    let z := 1 - Real.sin (Real.pi * (p₁.1 : ℝ)) ^ 2 * (1 - x1Last)
    have hz1 : 1 - z = Real.sin (Real.pi * (p₁.1 : ℝ)) ^ 2 * (1 - x1Last) := by ring
    have hz2 : 1 - z = Real.sin (Real.pi * (p₂.1 : ℝ)) ^ 2 * (1 - x2Last) := by linarith
    have hsq1 : Real.sqrt (2 * (1 - z)) =
        Real.sin (Real.pi * (p₁.1 : ℝ)) * Real.sqrt (2 * (1 - x1Last)) := by
      rw [hz1, show 2 * (Real.sin (Real.pi * (p₁.1 : ℝ)) ^ 2 * (1 - x1Last)) =
        Real.sin (Real.pi * (p₁.1 : ℝ)) ^ 2 * (2 * (1 - x1Last)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs1_nn]
    have hsq2 : Real.sqrt (2 * (1 - z)) =
        Real.sin (Real.pi * (p₂.1 : ℝ)) * Real.sqrt (2 * (1 - x2Last)) := by
      rw [hz2, show 2 * (Real.sin (Real.pi * (p₂.1 : ℝ)) ^ 2 * (1 - x2Last)) =
        Real.sin (Real.pi * (p₂.1 : ℝ)) ^ 2 * (2 * (1 - x2Last)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs2_nn]
    have hsq_pos : 0 < Real.sqrt (2 * (1 - z)) :=
      Real.sqrt_pos.mpr (by rw [hz1]; positivity)
    have hcos_mul : Real.cos (Real.pi * (p₁.1 : ℝ)) * Real.sqrt (2 * (1 - z)) =
        Real.cos (Real.pi * (p₂.1 : ℝ)) * Real.sqrt (2 * (1 - z)) :=
      calc Real.cos (Real.pi * (p₁.1 : ℝ)) * Real.sqrt (2 * (1 - z))
          = Real.sin (Real.pi * (p₁.1 : ℝ)) * Real.cos (Real.pi * (p₁.1 : ℝ)) *
              Real.sqrt (2 * (1 - x1Last)) := by rw [hsq1]; ring
        _ = Real.sin (Real.pi * (p₂.1 : ℝ)) * Real.cos (Real.pi * (p₂.1 : ℝ)) *
              Real.sqrt (2 * (1 - x2Last)) := hy
        _ = Real.cos (Real.pi * (p₂.1 : ℝ)) * Real.sqrt (2 * (1 - z)) := by rw [hsq2]; ring
    have hcos : Real.cos (Real.pi * (p₁.1 : ℝ)) = Real.cos (Real.pi * (p₂.1 : ℝ)) :=
      mul_right_cancel₀ hsq_pos.ne' hcos_mul
    have hpt1 := Real.strictAntiOn_cos.injOn
      ⟨mul_nonneg Real.pi_pos.le p₁.1.property.1, by nlinarith [Real.pi_pos, p₁.1.property.2]⟩
      ⟨mul_nonneg Real.pi_pos.le p₂.1.property.1, by nlinarith [Real.pi_pos, p₂.1.property.2]⟩ hcos
    have hp1 : p₁.1 = p₂.1 := Subtype.ext (mul_left_cancel₀ Real.pi_pos.ne' hpt1)
    have hp2 : p₁.2 = p₂.2 := by
      apply Subtype.ext
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [hp1] at hz
        have hs2_pos : 0 < Real.sin (Real.pi * (p₂.1 : ℝ)) ^ 2 := by
          rw [← hp1]; positivity
        nlinarith
      · have hk := hcoord k.castSucc.castSucc
        change spherePinchAux n p₁.1 p₁.2 k.castSucc.castSucc =
          spherePinchAux n p₂.1 p₂.2 k.castSucc.castSucc at hk
        rw [spherePinchAux_castSucc_castSucc, spherePinchAux_castSucc_castSucc, hp1] at hk
        have hs2_pos : 0 < Real.sin (Real.pi * (p₂.1 : ℝ)) ^ 2 := by
          rw [← hp1]; positivity
        exact mul_left_cancel₀ hs2_pos.ne' hk
    exact congrArg (Quotient.mk _) (Prod.ext hp1 hp2)

private lemma sphereReducedSuspensionPinch_surjective (n : ℕ) :
    Function.Surjective (sphereReducedSuspensionPinch n).toContinuousMap := by
  intro v
  by_cases hv : v = (pointedSphere (n + 1)).basepoint
  · exact ⟨(ReducedSuspension (pointedSphere n)).basepoint,
      (sphereReducedSuspensionPinch n).map_basepoint.trans hv.symm⟩
  · have hv_sum := sphere_sum_sq_castSucc_add_last (n + 1) v
    rw [Fin.sum_univ_castSucc] at hv_sum
    let z := (v.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
    let y := (v.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last n).castSucc
    let W := ∑ k : Fin n,
      ((v.val : EuclideanSpace ℝ (Fin (n + 2))) k.castSucc.castSucc) ^ 2
    have hz_ne : z ≠ 1 := fun hz1 ↦ hv (TauCeti.eq_sphereNorthPole_iff.mpr hz1)
    have hz_lt : z < 1 := lt_of_le_of_ne (sphere_last_le_one (n + 1) v) hz_ne
    have hz_pos : 0 < 1 - z := by linarith
    have h2z_pos : 0 < 2 * (1 - z) := by positivity
    have hsq_pos : 0 < Real.sqrt (2 * (1 - z)) := Real.sqrt_pos.mpr h2z_pos
    have hy_sq_lt : y ^ 2 < 2 * (1 - z) := by
      have hid : 2 * (1 - z) - y ^ 2 = (1 - z) ^ 2 + W := by
        change 2 * (1 - z) - y ^ 2 = (1 - z) ^ 2 + _
        linarith [hv_sum]
      have hpos : 0 < (1 - z) ^ 2 := sq_pos_of_pos hz_pos
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    let u := y / Real.sqrt (2 * (1 - z))
    have hu_sq_lt : u ^ 2 < 1 := by
      rw [div_pow, Real.sq_sqrt h2z_pos.le, div_lt_one h2z_pos]
      exact hy_sq_lt
    have hu_gt : -1 < u := by nlinarith
    have hu_lt : u < 1 := by nlinarith
    let θ := Real.arccos u
    let t : unitInterval :=
      ⟨θ / Real.pi, div_nonneg (Real.arccos_nonneg u) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi u)⟩
    have hpit : Real.pi * (t : ℝ) = θ := mul_div_cancel₀ θ Real.pi_pos.ne'
    have hcos : Real.cos (Real.pi * (t : ℝ)) = u := by
      rw [hpit]; exact Real.cos_arccos hu_gt.le hu_lt.le
    have hsin : Real.sin (Real.pi * (t : ℝ)) = Real.sqrt (1 - u ^ 2) := by
      rw [hpit]; exact Real.sin_arccos u
    have hs_pos : 0 < Real.sin (Real.pi * (t : ℝ)) := by
      rw [hsin]; exact Real.sqrt_pos.mpr (by linarith)
    let s := Real.sin (Real.pi * (t : ℝ))
    have hs_sq : s ^ 2 = ((1 - z) ^ 2 + W) / (2 * (1 - z)) := by
      change Real.sin (Real.pi * (t : ℝ)) ^ 2 = _
      rw [hsin, Real.sq_sqrt (by linarith)]
      have hW_eq : (1 - z) ^ 2 + W = 2 * (1 - z) - y ^ 2 := by linarith [hv_sum]
      rw [hW_eq, show u ^ 2 = y ^ 2 / (2 * (1 - z)) by rw [div_pow, Real.sq_sqrt h2z_pos.le]]
      field_simp [h2z_pos.ne']
    let xVec : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 <| Fin.snoc (α := fun _ ↦ ℝ)
        (fun k : Fin n ↦
          (v.val : EuclideanSpace ℝ (Fin (n + 2))) k.castSucc.castSucc / s ^ 2)
        (1 - (1 - z) / s ^ 2)
    have hx_norm : ‖xVec‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [xVec, Fin.snoc_castSucc, Fin.snoc_last]
      have hsumW :
          (∑ k : Fin n,
            ((v.val : EuclideanSpace ℝ (Fin (n + 2))) k.castSucc.castSucc /
              s ^ 2) ^ 2) = W / s ^ 4 := by
        simp only [div_pow, ← Finset.sum_div]
        change W / (s ^ 2) ^ 2 = W / s ^ 4
        ring
      rw [hsumW]
      have hs_rel : (1 - z) ^ 2 + W = 2 * (1 - z) * s ^ 2 := by
        have hmul := congrArg (· * (2 * (1 - z))) hs_sq
        rw [div_mul_cancel₀ _ h2z_pos.ne'] at hmul
        linarith
      have hs4_ne : s ^ 4 ≠ 0 := pow_ne_zero 4 hs_pos.ne'
      have h1_sq : (1 - (1 - z) / s ^ 2) ^ 2 =
          ((1 - z) ^ 2 - 2 * (1 - z) * s ^ 2 + s ^ 4) / s ^ 4 := by
        have hsub : 1 - (1 - z) / s ^ 2 = (s ^ 2 - (1 - z)) / s ^ 2 :=
          one_sub_div (pow_ne_zero 2 hs_pos.ne')
        rw [hsub, div_pow]
        congr 1 <;> ring
      rw [h1_sq, ← add_div]
      exact (div_eq_one_iff_eq hs4_ne).mpr (by linarith [hs_rel])
    let x : (pointedSphere n).carrier := ⟨xVec, mem_sphere_zero_iff_norm.mpr hx_norm⟩
    refine ⟨ReducedSuspension.mk (pointedSphere n) (t, x), ?_⟩
    change spherePinchMap n (t, x) = v
    apply Subtype.ext
    ext i
    have hxLast : (x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) =
        1 - (1 - z) / s ^ 2 := by simp [x, xVec]
    have hs2_ne : s ^ 2 ≠ 0 := (sq_pos_of_pos hs_pos).ne'
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
    · change spherePinchAux n t x (Fin.last (n + 1)) = z
      rw [spherePinchAux_last, hxLast]
      change 1 - s ^ 2 * (1 - (1 - (1 - z) / s ^ 2)) = z
      have hinner0 : 1 - (1 - (1 - z) / s ^ 2) = (1 - z) / s ^ 2 := by ring
      rw [hinner0, mul_div_cancel₀ _ hs2_ne]; ring
    · change spherePinchAux n t x (Fin.last n).castSucc = y
      rw [spherePinchAux_castSucc_last, hxLast, hcos]
      change s * (y / Real.sqrt (2 * (1 - z))) *
        Real.sqrt (2 * (1 - (1 - (1 - z) / s ^ 2))) = y
      have hinner : 2 * (1 - (1 - (1 - z) / s ^ 2)) = 2 * (1 - z) / s ^ 2 := by ring
      rw [hinner, Real.sqrt_div h2z_pos.le, Real.sqrt_sq hs_pos.le]
      field_simp [hs_pos.ne', hsq_pos.ne']
      change s * y = y * s
      ring
    · change spherePinchAux n t x k.castSucc.castSucc =
        (v.val : EuclideanSpace ℝ (Fin (n + 2))) k.castSucc.castSucc
      rw [spherePinchAux_castSucc_castSucc]
      have hxk : (x.val : EuclideanSpace ℝ (Fin (n + 1))) k.castSucc =
          (v.val : EuclideanSpace ℝ (Fin (n + 2))) k.castSucc.castSucc /
            s ^ 2 := by simp [x, xVec]
      rw [hxk]
      exact mul_div_cancel₀ _ hs2_ne

private lemma sphereReducedSuspensionPinch_bijective (n : ℕ) :
    Function.Bijective (sphereReducedSuspensionPinch n).toContinuousMap :=
  ⟨sphereReducedSuspensionPinch_injective n, sphereReducedSuspensionPinch_surjective n⟩

/-- Explicit homeomorphism $\bar{\rho}_n \colon \Sigma(S^n, e_n) \xrightarrow{\sim} S^{n+1}$
induced by `sphereReducedSuspensionPinch n`. -/
def sphereReducedSuspensionHomeomorph (n : ℕ) :
    (ReducedSuspension (pointedSphere n)).carrier ≃ₜ (pointedSphere (n + 1)).carrier :=
  (sphereReducedSuspensionPinch n).toContinuousMap.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (sphereReducedSuspensionPinch_bijective n))

/-- `sphereReducedSuspensionHomeomorph n` preserves the basepoints. -/
@[simp, grind =] theorem sphereReducedSuspensionHomeomorph_basepoint (n : ℕ) :
    sphereReducedSuspensionHomeomorph n (ReducedSuspension (pointedSphere n)).basepoint =
      (pointedSphere (n + 1)).basepoint :=
  (sphereReducedSuspensionPinch n).map_basepoint

/-- Pointed adjoint bonding map $\tilde{\sigma}_n \colon (S^n, e_n) \to \Omega(S^{n+1}, e_{n+1})$
of the sphere sequential spectrum. -/
def sphereAdjointStructureMap (n : ℕ) :
    pointedSphere n ⟶ PaperLib.BasedTopologicalSpace.loopFunctor.obj (pointedSphere (n + 1)) :=
  ReducedSuspension.curry (sphereReducedSuspensionPinch n)

end TauCeti.BasedTopologicalSpace

namespace TauCeti.TopSequentialSpectrum

/-- Sequential diagram $\mathbb{N} \to \mathsf{Top}_*$ sending $n \mapsto \Omega^n E_n$ with
transition morphisms $\Omega^n(\tilde{\sigma}_n^E) \colon \Omega^n E_n \to \Omega^{n+1} E_{n+1}$. -/
@[expose] def zeroSpaceDiagram (E : PaperLib.TopSequentialSpectrum.{u}) :
    ℕ ⥤ BasedTopologicalSpace.{u} :=
  Functor.ofSequence
    (X := fun n ↦ (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).obj (E.level n))
    fun n ↦
      (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map (E.adjointStructureMap n)

/-- The zero-th infinite loop space $\Omega^\infty E = \mathrm{colim}_{n \in \mathbb{N}}\,
U(\Omega^n E_n)$ in `TopCat.{u}` of a topological sequential spectrum $E$. -/
@[expose] def omegaInfty (E : PaperLib.TopSequentialSpectrum.{u}) : TopCat.{u} :=
  Limits.colimit (zeroSpaceDiagram E ⋙ BasedTopologicalSpace.forgetToTopCat)

/-- Canonical stage morphism $\iota_n^E \colon U(\Omega^n E_n) \to \Omega^\infty E$ in
`TopCat.{u}`. -/
@[expose] def omegaInftyStage (E : PaperLib.TopSequentialSpectrum.{u}) (n : ℕ) :
    BasedTopologicalSpace.forgetToTopCat.obj ((zeroSpaceDiagram E).obj n) ⟶ omegaInfty E :=
  Limits.colimit.ι (zeroSpaceDiagram E ⋙ BasedTopologicalSpace.forgetToTopCat) n

end TauCeti.TopSequentialSpectrum

namespace AlgebraicTopology

/-- Topological sphere sequential spectrum $\mathbb{S} = ((S^n, e_n), \tilde{\sigma}_n)_{n \ge 0}$.
-/
@[expose] def sphereSequentialSpectrum : PaperLib.TopSequentialSpectrum.{0} where
  level := TauCeti.BasedTopologicalSpace.pointedSphere
  adjointStructureMap := TauCeti.BasedTopologicalSpace.sphereAdjointStructureMap

/-- The infinite loop space $QS^0 = \Omega^\infty \mathbb{S} =
\mathrm{colim}_{n \in \mathbb{N}}\, \Omega^n S^n$ in `TopCat.{0}`. -/
@[expose] def QSZero : TopCat.{0} :=
  TauCeti.TopSequentialSpectrum.omegaInfty sphereSequentialSpectrum

/-- Definitional unfolding of `AlgebraicTopology.QSZero`. -/
lemma qsZero_def : QSZero = TauCeti.TopSequentialSpectrum.omegaInfty sphereSequentialSpectrum := rfl

/-- Canonical stage map $\iota_n \colon \Omega^n S^n \to QS^0$ in `TopCat.{0}`. -/
@[expose] def qsZeroStage (n : ℕ) :
    TopCat.of
      ((PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).obj
        (TauCeti.BasedTopologicalSpace.pointedSphere n)).carrier ⟶ QSZero :=
  TauCeti.TopSequentialSpectrum.omegaInftyStage sphereSequentialSpectrum n

/-- Distinguished basepoint $[0]_{\mathrm{pt}} = \iota_0(e_0) \in QS^0$ coming from the north pole
$e_0 = +1 \in S^0$. -/
def qsZeroPointZero : QSZero :=
  qsZeroStage 0 (TauCeti.sphereNorthPole 0)

/-- South pole $-e_0 \in S^0$. -/
def sphereZeroSouthPole : (TauCeti.BasedTopologicalSpace.pointedSphere 0).carrier :=
  ⟨-(TauCeti.sphereNorthPole 0 : EuclideanSpace ℝ (Fin 1)), by simp⟩

/-- Distinguished degree-$1$ component point $[1]_{\mathrm{pt}} = \iota_0(-e_0) \in QS^0$ coming
from the south pole $-e_0 \in S^0$. -/
def qsZeroPointOne : QSZero :=
  qsZeroStage 0 sphereZeroSouthPole

end AlgebraicTopology
