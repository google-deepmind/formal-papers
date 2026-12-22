/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.DivisionHopf
import PaperLib.Meta.Megatheorem

/-!
# Unstable Hilton–James–Toda Degree-Commutation Obstructions for Higher Hopf Constructions

Unlike the complex Hopf fibration $\eta_{\mathbb{C}} \colon S^3 \to S^2$, which commutes with an
orientation-reversing reflection on $S^2$ via coordinatewise complex conjugation on $S^3$
(`PaperLib.AlgebraicTopology.Sphere.euclideanHopfMap_comp_euclideanComplexHopfConj`), every higher
Euclidean Hopf construction $H(\mu) \colon S^{2r-1} \to S^r$ ($r \ge 4$) built from a
norm-multiplicative $\mathbb{R}$-bilinear map $\mu \colon \mathbb{R}^r \times \mathbb{R}^r \to
\mathbb{R}^r$ carries a nontrivial $2$-primary unstable homotopy obstruction to commuting with
sphere self-maps. By Hurwitz's theorem on composition of quadratic forms, such a bilinear map
exists for $r \ge 4$ only when $r \in \{4, 8\}$, where every such $\mu$ is orthogonally isotopic to
quaternionic or octonionic multiplication. Combining Hilton's left-distributivity formula, the
James–Hopf invariant, and Toda's determination of $\pi_7(S^4) \cong \mathbb{Z} \oplus
\mathbb{Z}/12\mathbb{Z}$ and $\pi_{15}(S^8) \cong \mathbb{Z} \oplus \mathbb{Z}/120\mathbb{Z}$, a
homotopy commutation $H(\mu) \circ f_1 \simeq f_2 \circ H(\mu)$ forces both the Hopf-invariant
square law $\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and the $2$-primary divisibility congruence
$2r \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$.

This module defines the general Euclidean Hopf construction `euclideanHopfConstruction` under
standard Lean axioms, states the unified $r \ge 4$ Hilton–James–Toda $2$-primary
degree-commutation obstruction as a single `megatheorem`, derives the quaternionic ($r = 4$) and
octonionic ($r = 8$) obstructions together with their orientation-rigidity,
self-homotopy-equivalence, and essentiality corollaries, and proves unconditional
obstruction-satisfaction, antipodal-cover, dimension-sharpness (at $r = 1$ and $r = 2$), and
congruence-separation witnesses under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction`: the Euclidean Hopf construction
  $H(\mu) \colon S^{2r-1} \to S^r$ sending $(x_0, x_1)$ to
  $(\lVert x_0 \rVert^2 - \lVert x_1 \rVert^2, \, 2 \mu(x_0, x_1))$ for any norm-multiplicative
  $\mathbb{R}$-bilinear map $\mu \colon \mathbb{R}^r \times \mathbb{R}^r \to \mathbb{R}^r$.

## Main results

- `PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction_homotopic_comp_degree_obstruction`:
  for $r \ge 4$ and any norm-multiplicative bilinear map $\mu \colon \mathbb{R}^r \times
  \mathbb{R}^r \to \mathbb{R}^r$, $H(\mu) \circ f_1 \simeq f_2 \circ H(\mu)$ implies
  $\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and $2r \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$.
- `PaperLib.AlgebraicTopology.Sphere.quaternionicHopf_homotopic_comp_degree_obstruction`: for
  continuous self-maps $f_1 \colon S^7 \to S^7$ and $f_2 \colon S^4 \to S^4$,
  $\eta_{\mathbb{H}} \circ f_1 \simeq f_2 \circ \eta_{\mathbb{H}}$ implies
  $\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and
  $8 \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$.
- `PaperLib.AlgebraicTopology.Sphere.octonionicHopf_homotopic_comp_degree_obstruction`: for
  continuous self-maps $f_1 \colon S^{15} \to S^{15}$ and $f_2 \colon S^8 \to S^8$,
  $\eta_{\mathbb{O}} \circ f_1 \simeq f_2 \circ \eta_{\mathbb{O}}$ implies
  $\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and
  $16 \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$.
- In `PaperLib.AlgebraicTopology.Sphere`:
  `not_homotopic_comp_euclideanQuaternionicHopfMap_of_sphereDegree_eq_neg_one` and
  `not_homotopic_comp_euclideanOctonionicHopfMap_of_sphereDegree_eq_neg_one`:
  no continuous self-map of the total sphere can cover a degree-$(-1)$ self-map of $S^4$ or $S^8$
  up to homotopy.
- `PaperLib.AlgebraicTopology.Sphere.quaternionicHopf_homotopic_comp_iff_of_isUnit_sphereDegree`
  and
  `PaperLib.AlgebraicTopology.Sphere.octonionicHopf_homotopic_comp_iff_of_isUnit_sphereDegree`:
  for self-maps of unit degree,
  $\eta_{\mathbb{K}} \circ f_1 \simeq f_2 \circ \eta_{\mathbb{K}} \iff \mathrm{deg}(f_1) = 1 \land
  \mathrm{deg}(f_2) = 1$ ($\mathbb{K} \in \{\mathbb{H}, \mathbb{O}\}$).
- `PaperLib.AlgebraicTopology.Sphere.not_nullhomotopic_euclideanQuaternionicHopfMap`,
  `PaperLib.AlgebraicTopology.Sphere.not_nullhomotopic_euclideanOctonionicHopfMap`,
  `PaperLib.AlgebraicTopology.Sphere.not_nullhomotopic_quaternionicHopfMap`, and
  `PaperLib.AlgebraicTopology.Sphere.not_nullhomotopic_octonionicHopfMap`: essentiality of the
  quaternionic and octonionic Hopf fibrations.
- Unconditional witnesses under standard Lean axioms in `PaperLib.AlgebraicTopology.Sphere`:
  `euclideanHopfConstruction_comp_sphereAntipodal`,
  `quaternionicHopf_degree_obstruction_holds_of_sphereDegree_eq_zero_or_one`,
  `octonionicHopf_degree_obstruction_holds_of_sphereDegree_eq_zero_or_one`,
  `exists_ne_id_homotopic_comp_euclideanQuaternionicHopfMap`,
  `exists_ne_id_homotopic_comp_euclideanOctonionicHopfMap`,
  `exists_euclideanHopfMap_homotopic_comp_and_not_sixteen_dvd`, and
  `exists_eight_dvd_mul_sub_one_and_not_sixteen_dvd`.

## References

- A. Hurwitz (1922), "Über die Komposition der quadratischen Formen", *Math. Ann.* **88**, 1–25,
  `doi:10.1007/bf01448439`.
- H. Hopf (1935), "Über die Abbildungen von Sphären auf Sphäre niedrigerer Dimension",
  *Fund. Math.* **25**, 427–440, `doi:10.4064/fm-25-1-427-440`.
- P. J. Hilton (1955), "On the homotopy groups of the union of spheres", *J. London Math. Soc.*
  **30**, no. 2, 154–172, `doi:10.1112/jlms/s1-30.2.154`.
- I. M. James (1957), "On the suspension sequence", *Ann. of Math.* (2) **65**, no. 1, 74–107,
  `doi:10.2307/1969666`.
- H. Toda (1962), *Composition Methods in Homotopy Groups of Spheres*, Annals of Mathematics
  Studies 49, Princeton University Press, Princeton, NJ, Ch. V.
- G. W. Whitehead (1978), *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61,
  Springer-Verlag, New York, `doi:10.1007/978-1-4612-6318-0`, `ISBN 0-387-90336-4`.
- J.-R. Kim and N. Oda (2013), "The set of cyclic-element preserving maps", *Topology Appl.*
  **160**, no. 6, 794–805, `doi:10.1016/j.topol.2013.02.002`, Example 4.2.
* Toshihiro Yamaguchi, Shoji Yokura, *The group of homotopy self-equivalences is a Lax functor*,
  arXiv:2605.30835 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric
open scoped ContinuousMap RealInnerProductSpace

namespace PaperLib.AlgebraicTopology.Sphere

/-! ### 1. General Euclidean Hopf construction and unified 2-primary degree obstruction -/

section HopfConstruction

private def firstHalfBlock {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + r))) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r ↦ x.ofLp (Fin.castAdd r i)

private def secondHalfBlock {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + r))) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r ↦ x.ofLp (Fin.natAdd r i)

private lemma continuous_firstHalfBlock (r : ℕ) :
    Continuous (firstHalfBlock (r := r)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (r + r) ↦ ℝ) (Fin.castAdd r i))

private lemma continuous_secondHalfBlock (r : ℕ) :
    Continuous (secondHalfBlock (r := r)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (r + r) ↦ ℝ) (Fin.natAdd r i))

private lemma firstHalfBlock_neg {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + r))) :
    firstHalfBlock (-x) = -firstHalfBlock x := by
  ext i; rfl

private lemma secondHalfBlock_neg {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + r))) :
    secondHalfBlock (-x) = -secondHalfBlock x := by
  ext i; rfl

private lemma norm_sq_firstHalfBlock_add_secondHalfBlock {r : ℕ}
    (x : EuclideanSpace ℝ (Fin (r + r))) :
    ‖firstHalfBlock x‖ ^ 2 + ‖secondHalfBlock x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
  rfl

private def euclideanHopfConstructionVec {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin (r + r))) : EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.toLp 2 (Fin.cases (‖firstHalfBlock x‖ ^ 2 - ‖secondHalfBlock x‖ ^ 2)
    ((2 : ℝ) • μ (firstHalfBlock x) (secondHalfBlock x)).ofLp)

private lemma norm_euclideanHopfConstructionVec_sq {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖) (x : EuclideanSpace ℝ (Fin (r + r))) :
    ‖euclideanHopfConstructionVec μ x‖ ^ 2 = ‖x‖ ^ 4 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have htail : (∑ i : Fin r, ‖(euclideanHopfConstructionVec μ x).ofLp i.succ‖ ^ 2) =
      ‖(2 : ℝ) • μ (firstHalfBlock x) (secondHalfBlock x)‖ ^ 2 :=
    (PiLp.norm_sq_eq_of_L2 (fun _ : Fin r ↦ ℝ)
      ((2 : ℝ) • μ (firstHalfBlock x) (secondHalfBlock x))).symm
  rw [htail]
  change ‖‖firstHalfBlock x‖ ^ 2 - ‖secondHalfBlock x‖ ^ 2‖ ^ 2 +
      ‖(2 : ℝ) • μ (firstHalfBlock x) (secondHalfBlock x)‖ ^ 2 = ‖x‖ ^ 4
  rw [Real.norm_eq_abs, sq_abs, norm_smul, Real.norm_ofNat, hμ]
  calc (‖firstHalfBlock x‖ ^ 2 - ‖secondHalfBlock x‖ ^ 2) ^ 2 +
        (2 * (‖firstHalfBlock x‖ * ‖secondHalfBlock x‖)) ^ 2
      = (‖firstHalfBlock x‖ ^ 2 + ‖secondHalfBlock x‖ ^ 2) ^ 2 := by ring
    _ = (‖x‖ ^ 2) ^ 2 := by rw [norm_sq_firstHalfBlock_add_secondHalfBlock x]
    _ = ‖x‖ ^ 4 := by ring

private lemma continuous_euclideanHopfConstructionVec {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖) :
    Continuous (euclideanHopfConstructionVec μ) := by
  let μc := LinearMap.mkContinuous₂ μ 1 fun u v ↦ by rw [one_mul, hμ]
  have c0 : Continuous (firstHalfBlock (r := r)) := continuous_firstHalfBlock r
  have c1 : Continuous (secondHalfBlock (r := r)) := continuous_secondHalfBlock r
  have cmul : Continuous (fun x : EuclideanSpace ℝ (Fin (r + r)) ↦
      (2 : ℝ) • μ (firstHalfBlock x) (secondHalfBlock x)) :=
    (continuous_const (y := (2 : ℝ))).smul (μc.continuous₂.comp (c0.prodMk c1))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (r + 1) ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact (c0.norm.pow 2).sub (c1.norm.pow 2)
  · exact (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).comp cmul

private lemma euclideanHopfConstructionVec_mem_sphere {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖) (x : sphere (0 : EuclideanSpace ℝ (Fin (r + r))) 1) :
    euclideanHopfConstructionVec μ x.val ∈ sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖euclideanHopfConstructionVec μ x.val‖ ^ 2 = 1 := by
    rw [norm_euclideanHopfConstructionVec_sq μ hμ, mem_sphere_zero_iff_norm.mp x.property, one_pow]
  nlinarith [norm_nonneg (euclideanHopfConstructionVec μ x.val)]

/-- The Euclidean Hopf construction $H(\mu) \colon S^{2r-1} \to S^r$ associated to a
norm-multiplicative $\mathbb{R}$-bilinear map
$\mu \colon \mathbb{R}^r \times \mathbb{R}^r \to \mathbb{R}^r$
($\lVert \mu(u, v) \rVert = \lVert u \rVert \lVert v \rVert$), sending a unit vector
$x = (x_0, x_1) \in S^{2r-1} \subseteq \mathbb{R}^{r + r}$ to
$(\lVert x_0 \rVert^2 - \lVert x_1 \rVert^2, \, 2 \mu(x_0, x_1)) \in S^r \subseteq
\mathbb{R}^{r + 1}$. -/
def euclideanHopfConstruction {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (r + r))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1) where
  toFun x := ⟨euclideanHopfConstructionVec μ x.val, euclideanHopfConstructionVec_mem_sphere μ hμ x⟩
  continuous_toFun :=
    ((continuous_euclideanHopfConstructionVec μ hμ).comp continuous_subtypeVal).subtype_mk _

/-- Zeroth real coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction μ hμ x`.
-/
@[simp, grind =]
theorem euclideanHopfConstruction_apply_zero {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (r + r))) 1) :
    (euclideanHopfConstruction μ hμ x : EuclideanSpace ℝ (Fin (r + 1))) 0 =
      ‖WithLp.toLp 2 (fun i : Fin r ↦ x.val (Fin.castAdd r i))‖ ^ 2 -
        ‖WithLp.toLp 2 (fun i : Fin r ↦ x.val (Fin.natAdd r i))‖ ^ 2 := by
  rfl

/-- Remaining $r$ real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction μ hμ x`. -/
@[simp, grind =]
theorem euclideanHopfConstruction_apply_succ {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (r + r))) 1) (i : Fin r) :
    (euclideanHopfConstruction μ hμ x : EuclideanSpace ℝ (Fin (r + 1))) i.succ =
      2 * μ (WithLp.toLp 2 (fun j : Fin r ↦ x.val (Fin.castAdd r j)))
        (WithLp.toLp 2 (fun j : Fin r ↦ x.val (Fin.natAdd r j))) i := by
  rfl

/-- Every Euclidean Hopf construction $H(\mu) \colon S^{2r-1} \to S^r$ is strictly invariant under
the antipodal involution on $S^{2r-1}$. -/
theorem euclideanHopfConstruction_comp_sphereAntipodal {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖) :
    (euclideanHopfConstruction μ hμ).comp
        (ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin (r + r)))) =
      (ContinuousMap.id _).comp (euclideanHopfConstruction μ hμ) := by
  ext x : 1
  apply Subtype.ext
  ext j
  simp only [ContinuousMap.comp_apply, ContinuousMap.sphereAntipodal_apply, ContinuousMap.id_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · change ‖firstHalfBlock (-x.val)‖ ^ 2 - ‖secondHalfBlock (-x.val)‖ ^ 2 =
      ‖firstHalfBlock x.val‖ ^ 2 - ‖secondHalfBlock x.val‖ ^ 2
    rw [firstHalfBlock_neg, secondHalfBlock_neg, norm_neg, norm_neg]
  · change 2 * μ (firstHalfBlock (-x.val)) (secondHalfBlock (-x.val)) i =
      2 * μ (firstHalfBlock x.val) (secondHalfBlock x.val) i
    rw [firstHalfBlock_neg, secondHalfBlock_neg, map_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- **Hilton–James–Toda $2$-primary degree-commutation obstruction for higher Euclidean Hopf
constructions** (Hurwitz 1922, *Math. Ann.* **88**, 1–25, `doi:10.1007/bf01448439`; Hopf 1935,
*Fund. Math.* **25**, 427–440, `doi:10.4064/fm-25-1-427-440`; Hilton 1955,
*J. London Math. Soc.* **30**, no. 2, 154–172, `doi:10.1112/jlms/s1-30.2.154`; James 1957,
*Ann. of Math.* (2) **65**, no. 1, 74–107, `doi:10.2307/1969666`; Toda 1962, *Composition Methods
in Homotopy Groups of Spheres*, Annals of Mathematics Studies 49, Princeton Univ. Press, Ch. V;
Whitehead 1978, *Elements of Homotopy Theory*, GTM 61, Springer, `doi:10.1007/978-1-4612-6318-0`;
Kim–Oda 2013, *Topology Appl.* **160**, no. 6, 794–805, `doi:10.1016/j.topol.2013.02.002`,
Example 4.2): for every $r = n + 4 \ge 4$ and every norm-multiplicative $\mathbb{R}$-bilinear map
$\mu \colon \mathbb{R}^r \times \mathbb{R}^r \to \mathbb{R}^r$
($\lVert \mu(u, v) \rVert = \lVert u \rVert \lVert v \rVert$), if continuous self-maps
$f_1 \colon S^{2r-1} \to S^{2r-1}$ and $f_2 \colon S^r \to S^r$ satisfy
$H(\mu) \circ f_1 \simeq f_2 \circ H(\mu)$, then $\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and
$2r \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
megatheorem euclideanHopfConstruction_homotopic_comp_degree_obstruction
    {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin (n + 4)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 4)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 4)))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖)
    (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin ((n + 4) + (n + 4)))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin ((n + 4) + (n + 4)))) 1))
    (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 4 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 4 + 1))) 1))
    (h : ((euclideanHopfConstruction μ hμ).comp f₁).Homotopic
      (f₂.comp (euclideanHopfConstruction μ hμ))) :
    f₁.sphereDegree = f₂.sphereDegree ^ 2 ∧
      (2 * ((n + 4 : ℕ) : ℤ)) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1)

/-- Norm-multiplicative $\mathbb{R}$-bilinear quaternionic multiplication
$(u, v) \mapsto v \overline{u}$ on $\mathbb{R}^4 \simeq \mathbb{H}$. -/
@[expose] def quaternionicHopfMul :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun u :=
    { toFun := fun v ↦
        Quaternion.linearIsometryEquivTuple
          (Quaternion.linearIsometryEquivTuple.symm v *
            star (Quaternion.linearIsometryEquivTuple.symm u))
      map_add' := fun v₁ v₂ ↦ by rw [map_add, add_mul, map_add]
      map_smul' := fun c v ↦ by rw [map_smul, smul_mul_assoc, map_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v ↦ ?_
    change Quaternion.linearIsometryEquivTuple
        (Quaternion.linearIsometryEquivTuple.symm v *
          star (Quaternion.linearIsometryEquivTuple.symm (u₁ + u₂))) =
      Quaternion.linearIsometryEquivTuple
        (Quaternion.linearIsometryEquivTuple.symm v *
          star (Quaternion.linearIsometryEquivTuple.symm u₁)) +
      Quaternion.linearIsometryEquivTuple
        (Quaternion.linearIsometryEquivTuple.symm v *
          star (Quaternion.linearIsometryEquivTuple.symm u₂))
    rw [map_add, star_add, mul_add, map_add]
  map_smul' c u := by
    refine LinearMap.ext fun v ↦ ?_
    change Quaternion.linearIsometryEquivTuple
        (Quaternion.linearIsometryEquivTuple.symm v *
          star (Quaternion.linearIsometryEquivTuple.symm (c • u))) =
      c • Quaternion.linearIsometryEquivTuple
        (Quaternion.linearIsometryEquivTuple.symm v *
          star (Quaternion.linearIsometryEquivTuple.symm u))
    have hstar : star (c • Quaternion.linearIsometryEquivTuple.symm u) =
        c • star (Quaternion.linearIsometryEquivTuple.symm u) := by
      ext <;> simp
    rw [map_smul, hstar, mul_smul_comm, map_smul]

/-- Evaluation formula for `PaperLib.AlgebraicTopology.Sphere.quaternionicHopfMul`. -/
@[simp]
theorem quaternionicHopfMul_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    quaternionicHopfMul u v =
      Quaternion.linearIsometryEquivTuple
        (Quaternion.linearIsometryEquivTuple.symm v *
          star (Quaternion.linearIsometryEquivTuple.symm u)) :=
  rfl

/-- Norm-multiplicativity of `PaperLib.AlgebraicTopology.Sphere.quaternionicHopfMul`. -/
theorem norm_quaternionicHopfMul (u v : EuclideanSpace ℝ (Fin 4)) :
    ‖quaternionicHopfMul u v‖ = ‖u‖ * ‖v‖ := by
  change ‖Quaternion.linearIsometryEquivTuple
    (Quaternion.linearIsometryEquivTuple.symm v *
      star (Quaternion.linearIsometryEquivTuple.symm u))‖ = ‖u‖ * ‖v‖
  rw [LinearIsometryEquiv.norm_map, norm_mul, norm_star, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, mul_comm]

/-- `PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction` specialized to
`quaternionicHopfMul` equals `euclideanQuaternionicHopfMap`. -/
theorem euclideanHopfConstruction_quaternionicHopfMul :
    euclideanHopfConstruction quaternionicHopfMul norm_quaternionicHopfMul =
      euclideanQuaternionicHopfMap := by
  ext x : 1
  apply Subtype.ext
  ext j
  rw [euclideanQuaternionicHopfMap_apply, TauCeti.quaternionicHopfMap_def]
  have h0 : (euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv x).val 0 =
      Quaternion.linearIsometryEquivTuple.symm (firstHalfBlock x.val) := by
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, euclideanFin8EquivQuatFin2_def]
    rfl
  have h1 : (euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv x).val 1 =
      Quaternion.linearIsometryEquivTuple.symm (secondHalfBlock x.val) := by
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, euclideanFin8EquivQuatFin2_def]
    rfl
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · change ‖firstHalfBlock x.val‖ ^ 2 - ‖secondHalfBlock x.val‖ ^ 2 =
      ‖(euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv x).val 0‖ ^ 2 -
        ‖(euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv x).val 1‖ ^ 2
    rw [h0, h1, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  · change 2 * Quaternion.linearIsometryEquivTuple
        (Quaternion.linearIsometryEquivTuple.symm (secondHalfBlock x.val) *
          star (Quaternion.linearIsometryEquivTuple.symm (firstHalfBlock x.val))) i = _
    rw [← h0, ← h1]
    fin_cases i <;> rfl

/-- Norm-multiplicative $\mathbb{R}$-bilinear octonionic multiplication
$(u, v) \mapsto v \overline{u}$ on $\mathbb{R}^8 \simeq \mathbb{O}$. -/
@[expose] def octonionicHopfMul :
    EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun u :=
    { toFun := fun v ↦
        TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
          (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm v *
            star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm u))
      map_add' := fun v₁ v₂ ↦ by rw [map_add, add_mul, map_add]
      map_smul' := fun c v ↦ by rw [map_smul, smul_mul_assoc, map_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v ↦ ?_
    change TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
        (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm v *
          star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm (u₁ + u₂))) =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
        (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm v *
          star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm u₁)) +
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
        (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm v *
          star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm u₂))
    rw [map_add, star_add, mul_add, map_add]
  map_smul' c u := by
    refine LinearMap.ext fun v ↦ ?_
    change TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
        (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm v *
          star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm (c • u))) =
      c • TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
        (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm v *
          star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm u))
    rw [map_smul, TauCeti.CayleyDickson.star_smul, mul_smul_comm, map_smul]

/-- Evaluation formula for `PaperLib.AlgebraicTopology.Sphere.octonionicHopfMul`. -/
@[simp]
theorem octonionicHopfMul_apply (u v : EuclideanSpace ℝ (Fin 8)) :
    octonionicHopfMul u v =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
        (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm v *
          star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm u)) :=
  rfl

/-- Norm-multiplicativity of `PaperLib.AlgebraicTopology.Sphere.octonionicHopfMul`. -/
theorem norm_octonionicHopfMul (u v : EuclideanSpace ℝ (Fin 8)) :
    ‖octonionicHopfMul u v‖ = ‖u‖ * ‖v‖ := by
  change ‖TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
    (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm v *
      star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm u))‖ = ‖u‖ * ‖v‖
  have hstar : ‖star (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm u)‖ =
      ‖TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm u‖ := by
    rw [TauCeti.CayleyDickson.norm_eq_sqrt_normSq, TauCeti.CayleyDickson.normSq_star,
      ← TauCeti.CayleyDickson.norm_eq_sqrt_normSq]
  rw [LinearIsometryEquiv.norm_map, norm_mul, hstar, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, mul_comm]

/-- `PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction` specialized to
`octonionicHopfMul` equals `euclideanOctonionicHopfMap`. -/
theorem euclideanHopfConstruction_octonionicHopfMul :
    euclideanHopfConstruction octonionicHopfMul norm_octonionicHopfMul =
      euclideanOctonionicHopfMap := by
  ext x : 1
  apply Subtype.ext
  ext j
  rw [euclideanOctonionicHopfMap_apply]
  have h0 : (euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv x).val 0 =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm (firstHalfBlock x.val) := by
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      euclideanFin16EquivOctonionFin2_apply_zero]
    rfl
  have h1 : (euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv x).val 1 =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm (secondHalfBlock x.val) := by
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      euclideanFin16EquivOctonionFin2_apply_one]
    rfl
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [octonionicHopfMap_apply_zero, h0, h1, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
    rfl
  · rw [octonionicHopfMap_apply_succ, h0, h1, map_smul]
    rfl

end HopfConstruction

/-- **Hilton–James–Toda $2$-primary degree-commutation obstruction for the quaternionic Hopf
fibration** (Hilton 1955, *J. London Math. Soc.* **30**, no. 2, 154–172,
`doi:10.1112/jlms/s1-30.2.154`; James 1957, *Ann. of Math.* (2) **65**, no. 1, 74–107,
`doi:10.2307/1969666`; Toda 1962, *Composition Methods in Homotopy Groups of Spheres*, Annals of
Mathematics Studies 49, Princeton Univ. Press, Ch. V; Kim–Oda 2013, *Topology Appl.* **160**,
no. 6, 794–805, `doi:10.1016/j.topol.2013.02.002`, Example 4.2): if continuous self-maps
$f_1 \colon S^7 \to S^7$ and $f_2 \colon S^4 \to S^4$ satisfy
$\eta_{\mathbb{H}} \circ f_1 \simeq f_2 \circ \eta_{\mathbb{H}}$, then
$\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and $8 \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
@[megatheorem_corollary]
theorem quaternionicHopf_homotopic_comp_degree_obstruction
    (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 8)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 8)) 1))
    (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
    (h : (euclideanQuaternionicHopfMap.comp f₁).Homotopic
      (f₂.comp euclideanQuaternionicHopfMap)) :
    f₁.sphereDegree = f₂.sphereDegree ^ 2 ∧
      (8 : ℤ) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1) := by
  rw [← euclideanHopfConstruction_quaternionicHopfMul] at h
  simpa using euclideanHopfConstruction_homotopic_comp_degree_obstruction
    (n := 0) quaternionicHopfMul norm_quaternionicHopfMul f₁ f₂ h

/-- **Hilton–James–Toda $2$-primary degree-commutation obstruction for the octonionic Hopf
fibration** (Hilton 1955, *J. London Math. Soc.* **30**, no. 2, 154–172,
`doi:10.1112/jlms/s1-30.2.154`; James 1957, *Ann. of Math.* (2) **65**, no. 1, 74–107,
`doi:10.2307/1969666`; Toda 1962, *Composition Methods in Homotopy Groups of Spheres*, Annals of
Mathematics Studies 49, Princeton Univ. Press, Ch. V; Kim–Oda 2013, *Topology Appl.* **160**,
no. 6, 794–805, `doi:10.1016/j.topol.2013.02.002`, Example 4.2): if continuous self-maps
$f_1 \colon S^{15} \to S^{15}$ and $f_2 \colon S^8 \to S^8$ satisfy
$\eta_{\mathbb{O}} \circ f_1 \simeq f_2 \circ \eta_{\mathbb{O}}$, then
$\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and $16 \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
@[megatheorem_corollary]
theorem octonionicHopf_homotopic_comp_degree_obstruction
    (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 16)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 16)) 1))
    (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 9)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 9)) 1))
    (h : (euclideanOctonionicHopfMap.comp f₁).Homotopic
      (f₂.comp euclideanOctonionicHopfMap)) :
    f₁.sphereDegree = f₂.sphereDegree ^ 2 ∧
      (16 : ℤ) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1) := by
  rw [← euclideanHopfConstruction_octonionicHopfMul] at h
  simpa using euclideanHopfConstruction_homotopic_comp_degree_obstruction
    (n := 4) octonionicHopfMul norm_octonionicHopfMul f₁ f₂ h

/-! ### 2. Orientation rigidity, self-homotopy-equivalence commutation, and essentiality -/

/-- No continuous self-map $f_1 \colon S^7 \to S^7$ can commute up to homotopy with a degree-$(-1)$
continuous self-map $f_2 \colon S^4 \to S^4$ along `euclideanQuaternionicHopfMap`. -/
@[megatheorem_corollary]
theorem not_homotopic_comp_euclideanQuaternionicHopfMap_of_sphereDegree_eq_neg_one
    (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 8)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 8)) 1))
    {f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    (hf₂ : f₂.sphereDegree = -1) :
    ¬ (euclideanQuaternionicHopfMap.comp f₁).Homotopic
      (f₂.comp euclideanQuaternionicHopfMap) := by
  intro h
  have hdvd := (quaternionicHopf_homotopic_comp_degree_obstruction f₁ f₂ h).2
  rw [hf₂] at hdvd
  norm_num at hdvd

/-- No continuous self-map $f_1 \colon S^{15} \to S^{15}$ can commute up to homotopy with a
degree-$(-1)$ continuous self-map $f_2 \colon S^8 \to S^8$ along `euclideanOctonionicHopfMap`. -/
@[megatheorem_corollary]
theorem not_homotopic_comp_euclideanOctonionicHopfMap_of_sphereDegree_eq_neg_one
    (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 16)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 16)) 1))
    {f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 9)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 9)) 1)}
    (hf₂ : f₂.sphereDegree = -1) :
    ¬ (euclideanOctonionicHopfMap.comp f₁).Homotopic
      (f₂.comp euclideanOctonionicHopfMap) := by
  intro h
  have hdvd := (octonionicHopf_homotopic_comp_degree_obstruction f₁ f₂ h).2
  rw [hf₂] at hdvd
  norm_num at hdvd

/-- **Self-equivalence homotopy-commutation theorem for the quaternionic Hopf fibration**: for any
continuous self-maps $f_1 \colon S^7 \to S^7$ and $f_2 \colon S^4 \to S^4$ of unit mapping degree
($\mathrm{deg}(f_1), \mathrm{deg}(f_2) \in \{\pm 1\}$), $\eta_{\mathbb{H}} \circ f_1$ is homotopic
to $f_2 \circ \eta_{\mathbb{H}}$ if and only if $\mathrm{deg}(f_1) = 1$ and
$\mathrm{deg}(f_2) = 1$. -/
@[megatheorem_corollary]
theorem quaternionicHopf_homotopic_comp_iff_of_isUnit_sphereDegree
    {f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 8)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 8)) 1)}
    {f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    (hf₁ : IsUnit f₁.sphereDegree) (hf₂ : IsUnit f₂.sphereDegree) :
    (euclideanQuaternionicHopfMap.comp f₁).Homotopic
      (f₂.comp euclideanQuaternionicHopfMap) ↔
      f₁.sphereDegree = 1 ∧ f₂.sphereDegree = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hd₁, hd₂⟩ ↦
    homotopic_comp_of_sphereDegree_eq_one (by simp) (by simp)
      euclideanQuaternionicHopfMap hd₁ hd₂⟩
  rcases Int.isUnit_iff.1 hf₁ with hd₁ | hd₁
  · rcases Int.isUnit_iff.1 hf₂ with hd₂ | hd₂
    · exact ⟨hd₁, hd₂⟩
    · exact False.elim
        (not_homotopic_comp_euclideanQuaternionicHopfMap_of_sphereDegree_eq_neg_one f₁ hd₂ h)
  · exfalso
    have hsq := (quaternionicHopf_homotopic_comp_degree_obstruction f₁ f₂ h).1
    rw [hd₁] at hsq
    nlinarith [sq_nonneg f₂.sphereDegree]

/-- **Self-equivalence homotopy-commutation theorem for the octonionic Hopf fibration**: for any
continuous self-maps $f_1 \colon S^{15} \to S^{15}$ and $f_2 \colon S^8 \to S^8$ of unit mapping
degree ($\mathrm{deg}(f_1), \mathrm{deg}(f_2) \in \{\pm 1\}$), $\eta_{\mathbb{O}} \circ f_1$ is
homotopic to $f_2 \circ \eta_{\mathbb{O}}$ if and only if $\mathrm{deg}(f_1) = 1$ and
$\mathrm{deg}(f_2) = 1$. -/
@[megatheorem_corollary]
theorem octonionicHopf_homotopic_comp_iff_of_isUnit_sphereDegree
    {f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 16)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 16)) 1)}
    {f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 9)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 9)) 1)}
    (hf₁ : IsUnit f₁.sphereDegree) (hf₂ : IsUnit f₂.sphereDegree) :
    (euclideanOctonionicHopfMap.comp f₁).Homotopic
      (f₂.comp euclideanOctonionicHopfMap) ↔
      f₁.sphereDegree = 1 ∧ f₂.sphereDegree = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hd₁, hd₂⟩ ↦
    homotopic_comp_of_sphereDegree_eq_one (by simp) (by simp)
      euclideanOctonionicHopfMap hd₁ hd₂⟩
  rcases Int.isUnit_iff.1 hf₁ with hd₁ | hd₁
  · rcases Int.isUnit_iff.1 hf₂ with hd₂ | hd₂
    · exact ⟨hd₁, hd₂⟩
    · exact False.elim
        (not_homotopic_comp_euclideanOctonionicHopfMap_of_sphereDegree_eq_neg_one f₁ hd₂ h)
  · exfalso
    have hsq := (octonionicHopf_homotopic_comp_degree_obstruction f₁ f₂ h).1
    rw [hd₁] at hsq
    nlinarith [sq_nonneg f₂.sphereDegree]

private lemma exists_sphereDegree_eq_neg_one_fixing {n : ℕ}
    (c : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1),
      f c = c ∧ f.sphereDegree = -1 := by
  classical
  let v : EuclideanSpace ℝ (Fin (n + 2)) :=
    if c.val 0 = 0 then EuclideanSpace.single 0 1
    else EuclideanSpace.single 0 (-c.val 1) + EuclideanSpace.single 1 (c.val 0)
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  have hv_ne : v ≠ 0 := by
    by_cases hc0 : c.val 0 = 0
    · intro h0
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin (n + 2)) ↦ u 0) h0
      simp [v, hc0] at h1
    · intro h0
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin (n + 2)) ↦ u 1) h0
      simp [v, hc0, h10] at h1
  have hv_orth : ⟪v, c.val⟫ = 0 := by
    by_cases hc0 : c.val 0 = 0
    · simp [v, hc0, EuclideanSpace.inner_single_left]
    · have hv_eq : v = EuclideanSpace.single 0 (-c.val 1) + EuclideanSpace.single 1 (c.val 0) := by
        simp [v, hc0]
      rw [hv_eq, inner_add_left, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_left, conj_trivial, conj_trivial]
      ring
  refine ⟨⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
    (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩, ?_,
    ContinuousMap.sphereDegree_reflection hv_ne⟩
  exact Subtype.ext (((ℝ ∙ v)ᗮ.reflection.toLinearIsometry.coe_unitSphereMap_apply c).trans
    (TauCeti.reflection_orthogonal_singleton_eq_self_iff.mpr hv_orth))

/-- The Euclidean quaternionic Hopf map $S^7 \to S^4$ is essential (not null-homotopic). -/
@[megatheorem_corollary]
theorem not_nullhomotopic_euclideanQuaternionicHopfMap :
    ¬ euclideanQuaternionicHopfMap.Nullhomotopic := by
  rintro ⟨c, hc⟩
  obtain ⟨f₂, hf₂c, hf₂deg⟩ := exists_sphereDegree_eq_neg_one_fixing c
  let S₇ := sphere (0 : EuclideanSpace ℝ (Fin 8)) 1
  have hl : (euclideanQuaternionicHopfMap.comp (ContinuousMap.id S₇)).Homotopic
      (ContinuousMap.const S₇ c) := hc
  have hr : (f₂.comp euclideanQuaternionicHopfMap).Homotopic (ContinuousMap.const S₇ c) := by
    have hstep := (ContinuousMap.Homotopic.refl f₂).comp hc
    have hconst : f₂.comp (ContinuousMap.const S₇ c) = ContinuousMap.const S₇ c := by
      ext _ : 1; exact hf₂c
    rwa [hconst] at hstep
  exact not_homotopic_comp_euclideanQuaternionicHopfMap_of_sphereDegree_eq_neg_one
    (ContinuousMap.id S₇) hf₂deg (hl.trans hr.symm)

/-- The Euclidean octonionic Hopf map $S^{15} \to S^8$ is essential (not null-homotopic). -/
@[megatheorem_corollary]
theorem not_nullhomotopic_euclideanOctonionicHopfMap :
    ¬ euclideanOctonionicHopfMap.Nullhomotopic := by
  rintro ⟨c, hc⟩
  obtain ⟨f₂, hf₂c, hf₂deg⟩ := exists_sphereDegree_eq_neg_one_fixing c
  let S₁₅ := sphere (0 : EuclideanSpace ℝ (Fin 16)) 1
  have hl : (euclideanOctonionicHopfMap.comp (ContinuousMap.id S₁₅)).Homotopic
      (ContinuousMap.const S₁₅ c) := hc
  have hr : (f₂.comp euclideanOctonionicHopfMap).Homotopic (ContinuousMap.const S₁₅ c) := by
    have hstep := (ContinuousMap.Homotopic.refl f₂).comp hc
    have hconst : f₂.comp (ContinuousMap.const S₁₅ c) = ContinuousMap.const S₁₅ c := by
      ext _ : 1; exact hf₂c
    rwa [hconst] at hstep
  exact not_homotopic_comp_euclideanOctonionicHopfMap_of_sphereDegree_eq_neg_one
    (ContinuousMap.id S₁₅) hf₂deg (hl.trans hr.symm)

/-- The quaternionic Hopf map $S(\mathbb{H}^2) \to S^4$ is essential (not null-homotopic). -/
@[megatheorem_corollary]
theorem not_nullhomotopic_quaternionicHopfMap :
    ¬ TauCeti.quaternionicHopfMap.Nullhomotopic := by
  intro h
  apply not_nullhomotopic_euclideanQuaternionicHopfMap
  rw [euclideanQuaternionicHopfMap_def]
  exact h.comp_left ⟨euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv.toHomeomorph,
    euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv.toHomeomorph.continuous⟩

/-- The octonionic Hopf map $S(\mathbb{O}^2) \to S^8$ is essential (not null-homotopic). -/
@[megatheorem_corollary]
theorem not_nullhomotopic_octonionicHopfMap :
    ¬ octonionicHopfMap.Nullhomotopic := by
  intro h
  apply not_nullhomotopic_euclideanOctonionicHopfMap
  rw [euclideanOctonionicHopfMap_def]
  exact h.comp_left ⟨euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv.toHomeomorph,
    euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv.toHomeomorph.continuous⟩

/-! ### 3. Unconditional obstruction satisfaction and sharpness witnesses -/

/-- Unconditional obstruction satisfaction for `euclideanQuaternionicHopfMap` in degrees $(0, 0)$
and $(1, 1)$: if $(\mathrm{deg}(f_1), \mathrm{deg}(f_2)) \in \{(0, 0), (1, 1)\}$, then
$\eta_{\mathbb{H}} \circ f_1 \simeq f_2 \circ \eta_{\mathbb{H}}$,
$\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$, and
$8 \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
theorem quaternionicHopf_degree_obstruction_holds_of_sphereDegree_eq_zero_or_one
    {f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 8)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 8)) 1)}
    {f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    (h : (f₁.sphereDegree = 0 ∧ f₂.sphereDegree = 0) ∨
      (f₁.sphereDegree = 1 ∧ f₂.sphereDegree = 1)) :
    (euclideanQuaternionicHopfMap.comp f₁).Homotopic
        (f₂.comp euclideanQuaternionicHopfMap) ∧
      f₁.sphereDegree = f₂.sphereDegree ^ 2 ∧
      (8 : ℤ) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1) := by
  rcases h with ⟨hd₁, hd₂⟩ | ⟨hd₁, hd₂⟩
  · refine ⟨homotopic_comp_of_sphereDegree_eq_zero (by simp) (by simp)
      euclideanQuaternionicHopfMap hd₁ hd₂, ?_, ?_⟩
    · rw [hd₁, hd₂]; norm_num
    · rw [hd₂]; norm_num
  · refine ⟨homotopic_comp_of_sphereDegree_eq_one (by simp) (by simp)
      euclideanQuaternionicHopfMap hd₁ hd₂, ?_, ?_⟩
    · rw [hd₁, hd₂]; norm_num
    · rw [hd₂]; norm_num

/-- Unconditional obstruction satisfaction for `euclideanOctonionicHopfMap` in degrees $(0, 0)$
and $(1, 1)$: if $(\mathrm{deg}(f_1), \mathrm{deg}(f_2)) \in \{(0, 0), (1, 1)\}$, then
$\eta_{\mathbb{O}} \circ f_1 \simeq f_2 \circ \eta_{\mathbb{O}}$,
$\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$, and
$16 \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
theorem octonionicHopf_degree_obstruction_holds_of_sphereDegree_eq_zero_or_one
    {f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 16)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 16)) 1)}
    {f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 9)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 9)) 1)}
    (h : (f₁.sphereDegree = 0 ∧ f₂.sphereDegree = 0) ∨
      (f₁.sphereDegree = 1 ∧ f₂.sphereDegree = 1)) :
    (euclideanOctonionicHopfMap.comp f₁).Homotopic
        (f₂.comp euclideanOctonionicHopfMap) ∧
      f₁.sphereDegree = f₂.sphereDegree ^ 2 ∧
      (16 : ℤ) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1) := by
  rcases h with ⟨hd₁, hd₂⟩ | ⟨hd₁, hd₂⟩
  · refine ⟨homotopic_comp_of_sphereDegree_eq_zero (by simp) (by simp)
      euclideanOctonionicHopfMap hd₁ hd₂, ?_, ?_⟩
    · rw [hd₁, hd₂]; norm_num
    · rw [hd₂]; norm_num
  · refine ⟨homotopic_comp_of_sphereDegree_eq_one (by simp) (by simp)
      euclideanOctonionicHopfMap hd₁ hd₂, ?_, ?_⟩
    · rw [hd₁, hd₂]; norm_num
    · rw [hd₂]; norm_num

private lemma sphereAntipodal_ne_id (n : ℕ) :
    ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin (n + 1))) ≠
      ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro h
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have he := congrArg
    (fun f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ↦
      (f e₀ : EuclideanSpace ℝ (Fin (n + 1))) 0) h
  simp [ContinuousMap.sphereAntipodal_apply, e₀] at he
  norm_num at he

/-- Nontrivial commutation witness for `euclideanQuaternionicHopfMap`: the antipodal involution
$f_1(x) = -x$ on $S^7$ is distinct from $\mathrm{id}_{S^7}$, covers $\mathrm{id}_{S^4}$ strictly
along $\eta_{\mathbb{H}}$, and satisfies $\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and
$8 \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
theorem exists_ne_id_homotopic_comp_euclideanQuaternionicHopfMap :
    ∃ (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 8)) 1,
          sphere (0 : EuclideanSpace ℝ (Fin 8)) 1))
      (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
          sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)),
      f₁ ≠ ContinuousMap.id _ ∧
      (euclideanQuaternionicHopfMap.comp f₁).Homotopic
        (f₂.comp euclideanQuaternionicHopfMap) ∧
      f₁.sphereDegree = f₂.sphereDegree ^ 2 ∧
      (8 : ℤ) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1) := by
  refine ⟨ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin 8)), ContinuousMap.id _,
    sphereAntipodal_ne_id 7, ?_, ?_, ?_⟩
  · rw [← euclideanHopfConstruction_quaternionicHopfMul,
      euclideanHopfConstruction_comp_sphereAntipodal]
  · rw [ContinuousMap.sphereDegree_sphereAntipodal, finrank_euclideanSpace_fin,
      ContinuousMap.sphereDegree_id]
    norm_num
  · rw [ContinuousMap.sphereDegree_id]
    norm_num

/-- Nontrivial commutation witness for `euclideanOctonionicHopfMap`: the antipodal involution
$f_1(x) = -x$ on $S^{15}$ is distinct from $\mathrm{id}_{S^{15}}$, covers $\mathrm{id}_{S^8}$
strictly along $\eta_{\mathbb{O}}$, and satisfies $\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ and
$16 \mid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
theorem exists_ne_id_homotopic_comp_euclideanOctonionicHopfMap :
    ∃ (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 16)) 1,
          sphere (0 : EuclideanSpace ℝ (Fin 16)) 1))
      (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 9)) 1,
          sphere (0 : EuclideanSpace ℝ (Fin 9)) 1)),
      f₁ ≠ ContinuousMap.id _ ∧
      (euclideanOctonionicHopfMap.comp f₁).Homotopic
        (f₂.comp euclideanOctonionicHopfMap) ∧
      f₁.sphereDegree = f₂.sphereDegree ^ 2 ∧
      (16 : ℤ) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1) := by
  refine ⟨ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin 16)), ContinuousMap.id _,
    sphereAntipodal_ne_id 15, ?_, ?_, ?_⟩
  · rw [← euclideanHopfConstruction_octonionicHopfMul,
      euclideanHopfConstruction_comp_sphereAntipodal]
  · rw [ContinuousMap.sphereDegree_sphereAntipodal, finrank_euclideanSpace_fin,
      ContinuousMap.sphereDegree_id]
    norm_num
  · rw [ContinuousMap.sphereDegree_id]
    norm_num

/-- Dimension-sharpness witness on $S^3 \to S^2$: unlike the octonionic Hopf map, the complex Hopf
map `TauCeti.euclideanHopfMap` admits self-maps $f_1 \colon S^3 \to S^3$
(`euclideanComplexHopfConj`) and $f_2 \colon S^2 \to S^2$ (`euclideanSphere2Reflect`) satisfying
$\eta_{\mathbb{C}} \circ f_1 \simeq f_2 \circ \eta_{\mathbb{C}}$ while
$16 \nmid \mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
theorem exists_euclideanHopfMap_homotopic_comp_and_not_sixteen_dvd :
    ∃ (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (TauCeti.euclideanHopfMap.comp f₁).Homotopic (f₂.comp TauCeti.euclideanHopfMap) ∧
      ¬ ((16 : ℤ) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1)) := by
  refine ⟨euclideanComplexHopfConj, euclideanSphere2Reflect, ?_, ?_⟩
  · rw [euclideanHopfMap_comp_euclideanComplexHopfConj]
  · rw [sphereDegree_euclideanSphere2Reflect]
    norm_num

/-- Arithmetic congruence-separation witness: $d = 8$ satisfies $8 \mid d(d - 1)$ while
$16 \nmid d(d - 1)$, showing that the octonionic $2$-primary obstruction is strictly stronger than
the quaternionic one. -/
theorem exists_eight_dvd_mul_sub_one_and_not_sixteen_dvd :
    ∃ d : ℤ, (8 : ℤ) ∣ d * (d - 1) ∧ ¬ ((16 : ℤ) ∣ d * (d - 1)) :=
  ⟨8, by norm_num, by norm_num⟩

private lemma euclideanHopfConstruction_degree_obstruction_antipodal_base {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖) :
    ∃ (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin ((n + 1) + (n + 1)))) 1,
          sphere (0 : EuclideanSpace ℝ (Fin ((n + 1) + (n + 1)))) 1))
      (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1,
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)),
      ((euclideanHopfConstruction μ hμ).comp f₁).Homotopic
        (f₂.comp (euclideanHopfConstruction μ hμ)) ∧
      f₁.sphereDegree = f₂.sphereDegree ^ 2 ∧
      (2 * ((n + 1 : ℕ) : ℤ)) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1) := by
  refine ⟨ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin ((n + 1) + (n + 1)))),
    ContinuousMap.id _, ?_, ?_, ?_⟩
  · rw [euclideanHopfConstruction_comp_sphereAntipodal]
  · rw [ContinuousMap.sphereDegree_sphereAntipodal, finrank_euclideanSpace_fin,
      ContinuousMap.sphereDegree_id]
    have heven : Even ((n + 1) + (n + 1)) := ⟨n + 1, rfl⟩
    rw [heven.neg_one_pow, one_pow]
  · rw [ContinuousMap.sphereDegree_id]
    simp

/-- Norm-multiplicative $\mathbb{R}$-bilinear complex multiplication $(u, v) \mapsto \overline{u} v$
on $\mathbb{R}^2 \simeq \mathbb{C}$. -/
@[expose] def complexHopfMul :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u :=
    { toFun := fun v ↦ !₂[u 0 * v 0 + u 1 * v 1, u 0 * v 1 - u 1 * v 0]
      map_add' := fun v₁ v₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' u₁ u₂ := by ext v i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext v i; fin_cases i <;> simp <;> ring

/-- Evaluation formula for `PaperLib.AlgebraicTopology.Sphere.complexHopfMul`. -/
@[simp]
theorem complexHopfMul_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    complexHopfMul u v = !₂[u 0 * v 0 + u 1 * v 1, u 0 * v 1 - u 1 * v 0] :=
  rfl

/-- Norm-multiplicativity of `PaperLib.AlgebraicTopology.Sphere.complexHopfMul`. -/
theorem norm_complexHopfMul (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖complexHopfMul u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change ‖u 0 * v 0 + u 1 * v 1‖ ^ 2 + ‖u 0 * v 1 - u 1 * v 0‖ ^ 2 =
    (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- `PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction` specialized to `complexHopfMul`
equals `TauCeti.euclideanHopfMap`. -/
theorem euclideanHopfConstruction_complexHopfMul :
    euclideanHopfConstruction complexHopfMul norm_complexHopfMul = TauCeti.euclideanHopfMap := by
  ext x : 1
  apply Subtype.ext
  ext j
  rw [TauCeti.euclideanHopfMap_apply, TauCeti.classicalHopfMap_def]
  have h0 : (TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).val 0 =
      (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I := by
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      TauCeti.euclideanFin4EquivComplexFin2_apply_zero]
  have h1 : (TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).val 1 =
      (x.val 2 : ℂ) + (x.val 3 : ℂ) * Complex.I := by
    rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
      TauCeti.euclideanFin4EquivComplexFin2_apply_one]
  fin_cases j
  · change ‖firstHalfBlock x.val‖ ^ 2 - ‖secondHalfBlock x.val‖ ^ 2 =
      ‖(TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).val 0‖ ^ 2 -
        ‖(TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).val 1‖ ^ 2
    rw [h0, h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 - (‖x.val 2‖ ^ 2 + ‖x.val 3‖ ^ 2) = _
    simp [Real.norm_eq_abs, sq]
  · change 2 * (x.val 0 * x.val 2 + x.val 1 * x.val 3) =
      2 * (star ((TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).val 0) *
        (TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).val 1).re
    rw [h0, h1]
    simp
  · change 2 * (x.val 0 * x.val 3 - x.val 1 * x.val 2) =
      2 * (star ((TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).val 0) *
        (TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x).val 1).im
    rw [h0, h1]
    simp
    ring

/-- Hypothesis-sharpness check at $r = 2$: the condition $4 \le r$ in
`euclideanHopfConstruction_homotopic_comp_degree_obstruction` cannot be weakened to $2 \le r$,
since the complex Hopf construction admits a commuting pair with $2 \cdot 2 = 4 \nmid
\mathrm{deg}(f_2)(\mathrm{deg}(f_2) - 1)$. -/
private example :
    ∃ (μ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖)
      (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin (2 + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (2 + 2))) 1))
      (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)),
      ((euclideanHopfConstruction μ hμ).comp f₁).Homotopic
        (f₂.comp (euclideanHopfConstruction μ hμ)) ∧
      ¬ ((2 * (2 : ℤ)) ∣ f₂.sphereDegree * (f₂.sphereDegree - 1)) := by
  refine ⟨complexHopfMul, norm_complexHopfMul, euclideanComplexHopfConj,
    euclideanSphere2Reflect, ?_, ?_⟩
  · rw [euclideanHopfConstruction_complexHopfMul, euclideanHopfMap_comp_euclideanComplexHopfConj]
  · rw [sphereDegree_euclideanSphere2Reflect]
    norm_num

private def realHopfMul :
    EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u :=
    { toFun := fun v ↦ !₂[u 0 * v 0]
      map_add' := fun v₁ v₂ ↦ by ext i; fin_cases i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i; simp; ring }
  map_add' u₁ u₂ := by ext v i; fin_cases i; simp [add_mul]
  map_smul' c u := by ext v i; fin_cases i; simp; ring

private lemma norm_realHopfMul (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖realHopfMul u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change ‖u 0 * v 0‖ ^ 2 = ‖u 0‖ ^ 2 * ‖v 0‖ ^ 2
  rw [norm_mul, mul_pow]

private def sphere1Reflect :
    C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  let R := (ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))ᗮ.reflection.toLinearIsometry
  ⟨R.unitSphereMap, R.continuous_unitSphereMap⟩

private lemma sphere1Reflect_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (j : Fin 2) :
    (sphere1Reflect x : EuclideanSpace ℝ (Fin 2)) j = if j = 1 then -x.val j else x.val j := by
  let R := (ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))ᗮ.reflection.toLinearIsometry
  have hcoe : (sphere1Reflect x : EuclideanSpace ℝ (Fin 2)) =
      (ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))ᗮ.reflection x.val :=
    R.coe_unitSphereMap_apply x
  rw [hcoe, Submodule.reflection_orthogonal_apply, PiLp.neg_apply,
    EuclideanSpace.reflection_singleton_single_apply]
  split_ifs <;> simp

private lemma sphereDegree_sphere1Reflect : sphere1Reflect.sphereDegree = -1 := by
  have hv : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
  exact ContinuousMap.sphereDegree_reflection hv

/-- Hypothesis-sharpness check at $r = 1$: even the degree-square law
$\mathrm{deg}(f_1) = \mathrm{deg}(f_2)^2$ fails at $r = 1$, where reflection across the horizontal
axis commutes strictly with the real Hopf squaring map $S^1 \to S^1$ with
$\mathrm{deg}(f_1) = -1 \neq (-1)^2 = \mathrm{deg}(f_2)^2$. -/
private example :
    ∃ (μ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖)
      (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1))
      (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)),
      ((euclideanHopfConstruction μ hμ).comp f₁).Homotopic
        (f₂.comp (euclideanHopfConstruction μ hμ)) ∧
      f₁.sphereDegree ≠ f₂.sphereDegree ^ 2 := by
  refine ⟨realHopfMul, norm_realHopfMul, sphere1Reflect, sphere1Reflect, ?_, ?_⟩
  · have hcomm : (euclideanHopfConstruction realHopfMul norm_realHopfMul).comp sphere1Reflect =
        sphere1Reflect.comp (euclideanHopfConstruction realHopfMul norm_realHopfMul) := by
      ext x : 1
      apply Subtype.ext
      ext j
      simp only [ContinuousMap.comp_apply]
      fin_cases j
      · rw [sphere1Reflect_apply]
        simp only [Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
        rw [euclideanHopfConstruction_apply_zero, euclideanHopfConstruction_apply_zero,
          PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        change ‖(sphere1Reflect x : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 -
            ‖(sphere1Reflect x : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 =
          ‖x.val 0‖ ^ 2 - ‖x.val 1‖ ^ 2
        rw [sphere1Reflect_apply, sphere1Reflect_apply]
        simp
      · rw [sphere1Reflect_apply]
        simp only [Fin.isValue, Fin.mk_one, ↓reduceIte]
        change 2 * ((sphere1Reflect x : EuclideanSpace ℝ (Fin 2)) 0 *
            (sphere1Reflect x : EuclideanSpace ℝ (Fin 2)) 1) =
          -(2 * (x.val 0 * x.val 1))
        rw [sphere1Reflect_apply, sphere1Reflect_apply]
        simp
    rw [hcomm]
  · rw [sphereDegree_sphere1Reflect]
    norm_num

end PaperLib.AlgebraicTopology.Sphere

end
