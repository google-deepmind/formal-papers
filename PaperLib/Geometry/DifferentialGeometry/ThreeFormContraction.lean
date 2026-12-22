module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Naturality
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Weitzenbock
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import PaperLib.Analysis.Calculus.DifferentialForm.AltAlgebra
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Order.Hom.PowersetCard

/-!
# Pointwise Three-Form Contractions, Norms, and Normal-Frame Differentiation

This module defines the pointwise circular contraction $H^2(u, v) = \langle \iota_u H, \iota_v H
\rangle$ and pointwise squared norm $|H|^2 = \langle H, H \rangle$ of a smooth differential
$3$-form $H \in \Omega^3(M)$ on a Riemannian manifold $(M, g)$, establishes orthonormal-basis
component expansions and trace relations, proves differentiability, and derives the
coordinate-free normal-frame differential identity linking $d^* H$, $\nabla H^2$, and $d|H|^2$
for closed $3$-forms.

## Main declarations

- `Manifold.alternatingFormInner_two_eq_sum`,
  `Manifold.alternatingFormInner_three_self_eq_sum`: orthonormal-basis expansions for inner
  products of alternating $2$-forms and $3$-forms.
- `Manifold.threeFormCircProd`, `Manifold.threeFormCircProd_def`,
  `Manifold.threeFormCircProd_eq_interior`, `Manifold.threeFormCircProd_comm`,
  `Manifold.threeFormCircProd_zero`, `Manifold.threeFormCircProd_zero_left`,
  `Manifold.threeFormCircProd_zero_right`, `Manifold.threeFormCircProd_self_nonneg`,
  `Manifold.threeFormCircProd_eq_sum`: pointwise circular contraction $H^2$ and its API.
- `Manifold.threeFormNormSq`, `Manifold.threeFormNormSq_def`, `Manifold.threeFormNormSq_zero`,
  `Manifold.threeFormNormSq_nonneg`, `Manifold.threeFormNormSq_eq_zero_iff`,
  `Manifold.threeFormNormSq_eq_sum`, `Manifold.threeFormNormSq_eq_sum_threeFormCircProd`:
  pointwise squared norm $|H|^2$ and its API.
- `Manifold.mdifferentiableAt_threeFormNormSq`,
  `Manifold.mdifferentiableAt_threeFormCircProd`,
  `Manifold.mvfderiv_threeFormNormSq_eq_two_mul_inner_codifferential_of_isNormalDomain`,
  `Manifold.mvfderiv_threeFormNormSq_eq_two_mul_inner_codifferential`: differentiability and
  coordinate-free differential identity linking $d^* H$, $\nabla H^2$, and $d|H|^2$ for closed
  $3$-forms.

- Following Garcia-Fernandez and Streets
  (*Generalized Ricci Flow*, AMS University Lecture Series 76, 2021, Chapter 4).

## References

* Miguel Pino Carmona, *Cylindrical generalized Ricci solitons in three dimensions*,
  arXiv:2606.03983 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle FiberBundle MeasureTheory Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Manifold

open TauCeti.Manifold

/-! ### 1. Orthonormal-basis expansions for alternating 2-forms and 3-forms -/

private theorem altMap3_swap01 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) : α ![v, u, w] = -α ![u, v, w] := by
  have hcomp : (![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1) = ![v, u, w] := by
    ext r; fin_cases r <;> rfl
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, hcomp] using
    α.map_swap ![u, v, w] (show (0 : Fin 3) ≠ 1 by decide)

private theorem altMap3_swap12 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) : α ![u, w, v] = -α ![u, v, w] := by
  have hcomp : (![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2) = ![u, w, v] := by
    ext r; fin_cases r <;> rfl
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, hcomp] using
    α.map_swap ![u, v, w] (show (1 : Fin 3) ≠ 2 by decide)

section AlternatingInnerSum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] [LinearOrder ι]

private noncomputable def ofLtPair : {p : ι × ι // p.1 < p.2} ≃ Set.powersetCard ι 2 :=
  ({ toFun := fun p ↦ OrderEmbedding.ofStrictMono ![p.val.1, p.val.2]
       (Fin.strictMono_iff_lt_succ.2 fun m ↦ by fin_cases m; exact p.property)
     invFun := fun e ↦ ⟨(e 0, e 1), e.strictMono (by decide)⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun e ↦ (by ext m; fin_cases m <;> rfl) } :
     {p : ι × ι // p.1 < p.2} ≃ (Fin 2 ↪o ι)).trans Set.powersetCard.ofFinEmbEquiv

/-- **Orthonormal-basis expansion of the inner product of alternating $2$-forms**: for any
orthonormal basis $(b_j)$ of $V$ and $\alpha, \beta \in \Lambda^2 V^*$,
$\langle \alpha, \beta \rangle = \frac{1}{2}\sum_{j,k} \alpha(b_j, b_k)\,\beta(b_j, b_k)$. -/
theorem alternatingFormInner_two_eq_sum (b : OrthonormalBasis ι ℝ V)
    (α β : V [⋀^Fin 2]→L[ℝ] ℝ) : TauCeti.alternatingFormInner V 2 α β =
      (1 / 2 : ℝ) * ∑ j, ∑ k, α ![b j, b k] * β ![b j, b k] := by
  classical
  let f (p : ι × ι) : ℝ := α ![b p.1, b p.2] * β ![b p.1, b p.2]
  have h1 : TauCeti.alternatingFormInner V 2 α β = ∑ p : ι × ι with p.1 < p.2, f p := by
    rw [TauCeti.alternatingFormInner_eq_sum b α β, ← Fintype.sum_equiv ofLtPair _ _ fun p ↦ by
        have hcomp : (b ∘ Set.powersetCard.ofFinEmbEquiv.symm (ofLtPair p)) =
            ![b p.val.1, b p.val.2] := by
          simp only [ofLtPair, Equiv.trans_apply, Equiv.symm_apply_apply]
          ext m; fin_cases m <;> rfl
        rw [hcomp],
      Finset.sum_subtype (Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2))
        (p := fun p : ι × ι ↦ p.1 < p.2) (fun _ ↦ by simp) f]
  have hgt : ∑ p : ι × ι with p.2 < p.1, f p = ∑ p : ι × ι with p.1 < p.2, f p := by
    refine Finset.sum_nbij Prod.swap (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨Prod.swap p, by simpa using hp, Prod.swap_swap p⟩) (fun p _ ↦ ?_)
    have hswap (γ : V [⋀^Fin 2]→L[ℝ] ℝ) : γ ![b p.2, b p.1] = -γ ![b p.1, b p.2] := by
      have hs := γ.map_swap ![b p.1, b p.2] (show (0 : Fin 2) ≠ 1 by decide)
      have hcomp : (![b p.1, b p.2] ∘ Equiv.swap (0 : Fin 2) 1) = ![b p.2, b p.1] := by
        ext m; fin_cases m <;> rfl
      simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, hcomp] using hs
    dsimp only [f]; rw [Prod.fst_swap, Prod.snd_swap, hswap α, hswap β]; ring
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : ι × ι ↦ p.1 < p.2) f).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 < p.2)) (fun p : ι × ι ↦ p.2 < p.1) f).symm
  have hfilt : (Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 < p.2)).filter
      (fun p : ι × ι ↦ p.2 < p.1) = Finset.univ.filter (fun p : ι × ι ↦ p.2 < p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩
  have hdiag : ∑ p ∈ (Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 < p.2)).filter
      (fun p : ι × ι ↦ ¬ p.2 < p.1), f p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    simp [f, α.map_eq_zero_of_eq ![b p.1, b p.2] (i := 0) (j := 1)
      (by simp [le_antisymm hp.2 hp.1]) (by decide)]
  rw [hfilt] at hsplit2
  have hall : ∑ j, ∑ k, α ![b j, b k] * β ![b j, b k] = ∑ p : ι × ι, f p :=
    (Fintype.sum_prod_type f).symm
  linarith

private noncomputable def ofLtTripleLocal :
    {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ≃ Set.powersetCard ι 3 :=
  ({ toFun := fun t ↦ OrderEmbedding.ofStrictMono ![t.val.1, t.val.2.1, t.val.2.2]
       (Fin.strictMono_iff_lt_succ.2 fun m ↦ by fin_cases m; exacts [t.property.1, t.property.2])
     invFun := fun e ↦ ⟨(e 0, e 1, e 2), e.strictMono (by decide), e.strictMono (by decide)⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun e ↦ (by ext m; fin_cases m <;> rfl) } :
     {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ≃ (Fin 3 ↪o ι)).trans
    Set.powersetCard.ofFinEmbEquiv

private def triplePerm (t : {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) :
    Fin 6 → ι × ι × ι
  | 0 => (t.val.1, t.val.2.1, t.val.2.2) | 1 => (t.val.1, t.val.2.2, t.val.2.1)
  | 2 => (t.val.2.1, t.val.1, t.val.2.2) | 3 => (t.val.2.1, t.val.2.2, t.val.1)
  | 4 => (t.val.2.2, t.val.1, t.val.2.1) | 5 => (t.val.2.2, t.val.2.1, t.val.1)

omit [Fintype ι] in
private theorem triplePerm_injective :
    Function.Injective (fun p : {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2} × Fin 6 ↦
      triplePerm p.1 p.2) := by
  rintro ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ h
  have h12 := ne_of_lt t₁.property.1; have h23 := ne_of_lt t₁.property.2
  have h13 := ne_of_lt (t₁.property.1.trans t₁.property.2)
  have ht : t₁ = t₂ := by
    have hset (t : {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) (r : Fin 6) :
        ({(triplePerm t r).1, (triplePerm t r).2.1, (triplePerm t r).2.2} : Finset ι) =
          {t.val.1, t.val.2.1, t.val.2.2} := by fin_cases r <;> simp only [triplePerm] <;> grind
    have hset' := (hset t₁ r₁).symm.trans
      ((congrArg (fun q : ι × ι × ι ↦ ({q.1, q.2.1, q.2.2} : Finset ι)) h).trans (hset t₂ r₂))
    apply Set.powersetCard.ofLtTriple.injective; ext x
    simpa [Set.powersetCard.val_ofLtTriple] using Finset.ext_iff.mp hset' x
  subst ht; fin_cases r₁ <;> fin_cases r₂ <;> simp only [triplePerm, Prod.mk.injEq] at h <;> grind

/-- **Orthonormal-basis expansion of the squared norm of an alternating $3$-form**: for any
orthonormal basis $(b_i)$ of $V$ and $\eta \in \Lambda^3 V^*$,
$\langle \eta, \eta \rangle = \frac{1}{6}\sum_{i,j,k} \eta(b_i, b_j, b_k)^2$. -/
theorem alternatingFormInner_three_self_eq_sum (b : OrthonormalBasis ι ℝ V)
    (η : V [⋀^Fin 3]→L[ℝ] ℝ) : TauCeti.alternatingFormInner V 3 η η =
      (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, η ![b i, b j, b k] ^ 2 := by
  classical
  have h1 : TauCeti.alternatingFormInner V 3 η η =
      ∑ t : {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2},
        η ![b t.val.1, b t.val.2.1, b t.val.2.2] ^ 2 := by
    rw [TauCeti.alternatingFormInner_eq_sum b η η]
    refine (Fintype.sum_equiv ofLtTripleLocal _ _ fun t ↦ ?_).symm
    have hcomp : (b ∘ Set.powersetCard.ofFinEmbEquiv.symm (ofLtTripleLocal t)) =
        ![b t.val.1, b t.val.2.1, b t.val.2.2] := by
      simp only [ofLtTripleLocal, Equiv.trans_apply, Equiv.symm_apply_apply]
      ext m; fin_cases m <;> rfl
    rw [hcomp, sq]
  have hsq (t : {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) (r : Fin 6) :
      η ![b (triplePerm t r).1, b (triplePerm t r).2.1, b (triplePerm t r).2.2] ^ 2 =
        η ![b t.val.1, b t.val.2.1, b t.val.2.2] ^ 2 := by
    fin_cases r <;> simp only [triplePerm]
    · rw [altMap3_swap12, neg_sq]
    · rw [altMap3_swap01, neg_sq]
    · rw [altMap3_swap12, altMap3_swap01, neg_neg]
    · rw [altMap3_swap01, altMap3_swap12, neg_neg]
    · rw [altMap3_swap12, altMap3_swap01, altMap3_swap12]; ring
  have himg : ∑ p : ι × ι × ι, η ![b p.1, b p.2.1, b p.2.2] ^ 2 =
      ∑ p ∈ Finset.univ.image
        (fun q : {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2} × Fin 6 ↦ triplePerm q.1 q.2),
        η ![b p.1, b p.2.1, b p.2.2] ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
    have hp' {t} {r : Fin 6} (htr : triplePerm t r = p) : False :=
      hp (Finset.mem_image.mpr ⟨(t, r), Finset.mem_univ _, htr⟩)
    by_cases h12e : p.1 = p.2.1
    · rw [η.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp [h12e]) (by decide)]; ring
    by_cases h13e : p.1 = p.2.2
    · rw [η.map_eq_zero_of_eq _ (i := 0) (j := 2) (by simp [h13e]) (by decide)]; ring
    by_cases h23e : p.2.1 = p.2.2
    · rw [η.map_eq_zero_of_eq _ (i := 1) (j := 2) (by simp [h23e]) (by decide)]; ring
    exfalso; rcases lt_or_gt_of_ne h12e with h12' | h21
    · rcases lt_or_gt_of_ne h23e with h23 | h32
      · exact hp' (t := ⟨(p.1, p.2.1, p.2.2), h12', h23⟩) (r := 0) rfl
      · rcases lt_or_gt_of_ne h13e with h13 | h31
        · exact hp' (t := ⟨(p.1, p.2.2, p.2.1), h13, h32⟩) (r := 1) rfl
        · exact hp' (t := ⟨(p.2.2, p.1, p.2.1), h31, h12'⟩) (r := 3) rfl
    · rcases lt_or_gt_of_ne h13e with h13 | h31
      · exact hp' (t := ⟨(p.2.1, p.1, p.2.2), h21, h13⟩) (r := 2) rfl
      · rcases lt_or_gt_of_ne h23e with h23 | h32
        · exact hp' (t := ⟨(p.2.1, p.2.2, p.1), h23, h31⟩) (r := 4) rfl
        · exact hp' (t := ⟨(p.2.2, p.2.1, p.1), h32, h21⟩) (r := 5) rfl
  rw [show ∑ i, ∑ j, ∑ k, η ![b i, b j, b k] ^ 2 =
      ∑ p : ι × ι × ι, η ![b p.1, b p.2.1, b p.2.2] ^ 2 by simp [Fintype.sum_prod_type],
    himg, Finset.sum_image (fun a _ b' _ hab ↦ triplePerm_injective hab),
    Fintype.sum_prod_type, Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ hsq t r]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum, h1]; ring

end AlternatingInnerSum

/-! ### 2. Pointwise circular contraction and squared norm of a 3-form -/

section ThreeFormNorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **pointwise circular contraction** $H^2(u, v) = \langle \iota_u H, \iota_v H \rangle$ of
a smooth $3$-form $H \in \Omega^3(M)$ on tangent vectors $u, v \in T_x M$. In any orthonormal
basis $(e_j)$ of $T_x M$, $H^2(u, v) = \frac{1}{2}\sum_{j,k} H_x(u, e_j, e_k)\,H_x(v, e_j, e_k)$.
-/
def threeFormCircProd (H : SmoothForm I M ℝ 3) (x : M) (u v : TangentSpace I x) : ℝ :=
  TauCeti.alternatingFormInner (TangentSpace I x) 2
    (ContinuousAlternatingMap.curryLeft (H.val x) u)
    (ContinuousAlternatingMap.curryLeft (H.val x) v)

/-- The **pointwise squared norm** $|H|_x^2 = \langle H_x, H_x \rangle$ of a smooth $3$-form
$H \in \Omega^3(M)$. -/
def threeFormNormSq (H : SmoothForm I M ℝ 3) (x : M) : ℝ :=
  TauCeti.alternatingFormInner (TangentSpace I x) 3 (H.val x) (H.val x)

/-- Definitional unfolding of `Manifold.threeFormCircProd`. -/
theorem threeFormCircProd_def (H : SmoothForm I M ℝ 3) (x : M) (u v : TangentSpace I x) :
    threeFormCircProd I H x u v = TauCeti.alternatingFormInner (TangentSpace I x) 2
      (ContinuousAlternatingMap.curryLeft (H.val x) u)
      (ContinuousAlternatingMap.curryLeft (H.val x) v) := threeFormCircProd.eq_def ..

/-- Characterization of `Manifold.threeFormCircProd` via `RoughForm.interior` along any two
tangent vector fields `X, Y`. -/
theorem threeFormCircProd_eq_interior (H : SmoothForm I M ℝ 3)
    (X Y : (x : M) → TangentSpace I x) (x : M) :
    threeFormCircProd I H x (X x) (Y x) = TauCeti.alternatingFormInner (TangentSpace I x) 2
      (RoughForm.interior X (H : RoughForm I M ℝ 3) x)
      (RoughForm.interior Y (H : RoughForm I M ℝ 3) x) := by
  rw [threeFormCircProd_def, RoughForm.interior_apply_eq_curryLeft,
    RoughForm.interior_apply_eq_curryLeft]; rfl

/-- Definitional unfolding of `Manifold.threeFormNormSq`. -/
theorem threeFormNormSq_def (H : SmoothForm I M ℝ 3) (x : M) :
    threeFormNormSq I H x = TauCeti.alternatingFormInner (TangentSpace I x) 3 (H.val x) (H.val x) :=
  threeFormNormSq.eq_def ..

/-- The circular contraction $H^2(u, v)$ is symmetric in $u$ and $v$. -/
theorem threeFormCircProd_comm (H : SmoothForm I M ℝ 3) (x : M) (u v : TangentSpace I x) :
    threeFormCircProd I H x u v = threeFormCircProd I H x v u := by
  rw [threeFormCircProd_def, threeFormCircProd_def, TauCeti.alternatingFormInner_comm]

/-- The circular contraction of the zero $3$-form vanishes identically. -/
@[simp, grind =] theorem threeFormCircProd_zero (x : M) (u v : TangentSpace I x) :
    threeFormCircProd I 0 x u v = 0 := by
  have h0 : ContinuousAlternatingMap.curryLeft ((0 : SmoothForm I M ℝ 3).val x) u = 0 := by
    ext η; simp
  rw [threeFormCircProd_def, h0, map_zero, LinearMap.zero_apply]

/-- The circular contraction vanishes when its first tangent vector is zero. -/
@[simp, grind =] theorem threeFormCircProd_zero_left (H : SmoothForm I M ℝ 3) (x : M)
    (v : TangentSpace I x) : threeFormCircProd I H x 0 v = 0 := by
  rw [threeFormCircProd_def, map_zero, map_zero, LinearMap.zero_apply]

/-- The circular contraction vanishes when its second tangent vector is zero. -/
@[simp, grind =] theorem threeFormCircProd_zero_right (H : SmoothForm I M ℝ 3) (x : M)
    (u : TangentSpace I x) : threeFormCircProd I H x u 0 = 0 := by
  rw [threeFormCircProd_comm, threeFormCircProd_zero_left]

/-- The diagonal of $H^2$ is nonnegative: $H^2(u, u) \ge 0$. -/
theorem threeFormCircProd_self_nonneg (H : SmoothForm I M ℝ 3) (x : M) (u : TangentSpace I x) :
    0 ≤ threeFormCircProd I H x u u := by
  rw [threeFormCircProd_def]; exact TauCeti.alternatingFormInner_self_nonneg _

/-- The squared norm of the zero $3$-form vanishes identically. -/
@[simp, grind =] theorem threeFormNormSq_zero (x : M) : threeFormNormSq I 0 x = 0 := by
  simp [threeFormNormSq_def]

/-- The pointwise squared norm $|H|_x^2$ is nonnegative. -/
theorem threeFormNormSq_nonneg (H : SmoothForm I M ℝ 3) (x : M) :
    0 ≤ threeFormNormSq I H x := by
  rw [threeFormNormSq_def]; exact TauCeti.alternatingFormInner_self_nonneg _

/-- The pointwise squared norm $|H|_x^2$ vanishes if and only if $H_x = 0$. -/
@[simp] theorem threeFormNormSq_eq_zero_iff (H : SmoothForm I M ℝ 3) (x : M) :
    threeFormNormSq I H x = 0 ↔ H.val x = 0 := by
  rw [threeFormNormSq_def, TauCeti.alternatingFormInner_self_eq_zero]

/-- **Orthonormal-basis expansion of $H^2$**: in any orthonormal basis $(b_j)$ of $T_x M$,
$H^2(u, v) = \frac{1}{2}\sum_{j, k} H_x(u, b_j, b_k)\,H_x(v, b_j, b_k)$. -/
theorem threeFormCircProd_eq_sum (H : SmoothForm I M ℝ 3) (x : M)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) : threeFormCircProd I H x u v =
      (1 / 2 : ℝ) * ∑ j, ∑ k, H.val x ![u, b j, b k] * H.val x ![v, b j, b k] := by
  rw [threeFormCircProd_def, alternatingFormInner_two_eq_sum b]; congr 1

/-- **Orthonormal-basis triple-sum expansion of $|H|^2$**: in any orthonormal basis $(b_i)$ of
$T_x M$, $|H|_x^2 = \frac{1}{6}\sum_{i, j, k} H_x(b_i, b_j, b_k)^2$. -/
theorem threeFormNormSq_eq_sum (H : SmoothForm I M ℝ 3) (x : M)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    threeFormNormSq I H x = (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, H.val x ![b i, b j, b k] ^ 2 := by
  rw [threeFormNormSq_def, alternatingFormInner_three_self_eq_sum b]

/-- **Trace relation between $|H|^2$ and $H^2$**: in any orthonormal basis $(b_i)$ of $T_x M$,
$|H|_x^2 = \frac{1}{3}\sum_i H^2(b_i, b_i)$. -/
theorem threeFormNormSq_eq_sum_threeFormCircProd (H : SmoothForm I M ℝ 3) (x : M)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    threeFormNormSq I H x = (1 / 3 : ℝ) * ∑ i, threeFormCircProd I H x (b i) (b i) := by
  rw [threeFormNormSq_eq_sum I H x b]; simp_rw [threeFormCircProd_eq_sum I H x b, sq]
  rw [← Finset.mul_sum]; ring

end ThreeFormNorms

/-! ### 3. Normal-frame differentiation, differentiability, and divergence-norm identity -/

section NormalFrameDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem alt3_eq_of_lt {ι : Type*} [LinearOrder ι] (f g : ι → ι → ι → ℝ)
    (hf01 : ∀ a c d, f c a d = -f a c d) (hf12 : ∀ a c d, f a d c = -f a c d)
    (hg01 : ∀ a c d, g c a d = -g a c d) (hg12 : ∀ a c d, g a d c = -g a c d)
    (hlt : ∀ {a c d}, a < c → c < d → f a c d = g a c d) (a c d : ι) : f a c d = g a c d := by
  by_cases hdup : a = c ∨ a = d ∨ c = d
  · rcases hdup with rfl | rfl | rfl
    · have h1 := hf01 a a d; have h2 := hg01 a a d; linarith
    · have h1 := hf01 a c a; have h2 := hf12 c a a; have h3 := hf01 c a a
      have h4 := hg01 a c a; have h5 := hg12 c a a; have h6 := hg01 c a a; linarith
    · have h1 := hf12 a c c; have h2 := hg12 a c c; linarith
  · push Not at hdup; rcases lt_or_gt_of_ne hdup.1 with h12 | h21
    · rcases lt_or_gt_of_ne hdup.2.2 with h23 | h32
      · exact hlt h12 h23
      · rcases lt_or_gt_of_ne hdup.2.1 with h13 | h31
        · rw [hf12, hg12, hlt h13 h32]
        · rw [hf12, hf01, hg12, hg01, hlt h31 h12]
    · rcases lt_or_gt_of_ne hdup.2.1 with h13 | h31
      · rw [hf01, hg01, hlt h21 h13]
      · rcases lt_or_gt_of_ne hdup.2.2 with h23 | h32
        · rw [hf01, hf12, hg01, hg12, hlt h23 h31]
        · rw [hf01, hf12, hf01, hg01, hg12, hg01, hlt h32 h21]

private theorem alternatingFormEquiv_wedgeLeft
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) {l : ℕ} (y : ⋀[ℝ]^l V) :
    TauCeti.alternatingFormEquiv V (l + 1) (TauCeti.ExteriorAlgebra.wedgeLeft u l y) =
      ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 1 + l = l + 1))
        ((TauCeti.alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 ![u])).wedge
          (TauCeti.alternatingFormEquiv V l y)) := by
  let L₁ : ⋀[ℝ]^l V →ₗ[ℝ] V [⋀^Fin (l + 1)]→L[ℝ] ℝ :=
    (TauCeti.alternatingFormEquiv V (l + 1)).toLinearMap.comp
      (TauCeti.ExteriorAlgebra.wedgeLeft u l)
  let L₂ : ⋀[ℝ]^l V →ₗ[ℝ] V [⋀^Fin (l + 1)]→L[ℝ] ℝ :=
    { toFun z := ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 1 + l = l + 1))
        ((TauCeti.alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 ![u])).wedge
          (TauCeti.alternatingFormEquiv V l z))
      map_add' z₁ z₂ := by ext w; simp [ContinuousAlternatingMap.domDomCongr_apply]
      map_smul' c z := by ext w; simp [ContinuousAlternatingMap.domDomCongr_apply] }
  suffices h : L₁ = L₂ from LinearMap.congr_fun h y
  refine exteriorPower.linearMap_ext (R := ℝ) (M := V) (n := l) (AlternatingMap.ext fun v ↦ ?_)
  change L₁ (exteriorPower.ιMulti ℝ l v) = L₂ (exteriorPower.ιMulti ℝ l v)
  dsimp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hsub : exteriorPower.wedge ℝ V 1 l (exteriorPower.ιMulti ℝ 1 ![u])
      (exteriorPower.ιMulti ℝ l v) = exteriorPower.ιMulti ℝ (1 + l) (Fin.append ![u] v) :=
    Subtype.ext (by simp only [exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti])
  rw [TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, ← TauCeti.alternatingFormEquiv_wedge, hsub]
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [ContinuousAlternatingMap.domDomCongr_apply, TauCeti.alternatingFormEquiv_ιMulti_apply,
    TauCeti.alternatingFormEquiv_ιMulti_apply]
  rw [← Matrix.det_reindex_self (finCongr (by omega : 1 + l = l + 1))]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
  congr 1
  cases j using Fin.cases with
  | zero => rfl
  | succ j' =>
    rw [Fin.append, show (finCongr (by omega : 1 + l = l + 1)).symm j'.succ = Fin.natAdd 1 j' from
      Fin.ext (by simp; omega)]
    simp

private theorem curryLeft_eq_smul_formHodgeStar_wedge_formHodgeStar
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {m k l : ℕ} [_i : Fact (Module.finrank ℝ V = m)] (o : _root_.Orientation ℝ V (Fin m))
    (hkl : k + 1 + l = Module.finrank ℝ V) (hlk : l + 1 + k = Module.finrank ℝ V)
    (u : V) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) : α.curryLeft u = (-1 : ℝ) ^ (Module.finrank ℝ V * k) •
      o.formHodgeStar hlk
        (ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 1 + l = l + 1))
          ((TauCeti.alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 ![u])).wedge
            (o.formHodgeStar hkl α))) := by
  obtain ⟨a, rfl⟩ := (TauCeti.alternatingFormEquiv V (k + 1)).surjective α
  rw [← TauCeti.alternatingFormEquiv_koszulDifferential,
    o.koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar u hkl hlk a,
    map_smul, _root_.Orientation.formHodgeStar_alternatingFormEquiv o hkl a,
    ← alternatingFormEquiv_wedgeLeft u (o.hodgeStar hkl a),
    _root_.Orientation.formHodgeStar_alternatingFormEquiv o hlk]

private def normalFrame {p : M} (U : Set (TangentSpace I p))
    (i : Fin (Module.finrank ℝ (TangentSpace I p))) (q : M) : TangentSpace I q :=
  normalOrthonormalFrame I M p U (stdOrthonormalBasis ℝ (TangentSpace I p)) i q

private theorem mdifferentiableAt_normalFrame [T2Space M] [I.Boundaryless]
    {p : M} {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    (i : Fin (Module.finrank ℝ (TangentSpace I p))) :
    MDiffAt (T% (normalFrame (I := I) U i)) p :=
  ((hU.contMDiffOn_normalOrthonormalFrame _ i).contMDiffAt
    (hU.isOpen_image.mem_nhds hU.self_mem_image)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
private theorem mdifferentiableAt_threeForm_apply (H : SmoothForm I M ℝ 3) {p : M}
    {v₀ v₁ v₂ : Π q : M, TangentSpace I q}
    (h₀ : MDiffAt (T% v₀) p) (h₁ : MDiffAt (T% v₁) p) (h₂ : MDiffAt (T% v₂) p) :
    MDifferentiableAt I 𝓘(ℝ) (fun q ↦ H.val q ![v₀ q, v₁ q, v₂ q]) p := by
  have hv (r : Fin 3) : MDiffAt (T% (fun q ↦ (![v₀ q, v₁ q, v₂ q] : Fin 3 → _) r)) p := by
    fin_cases r <;> assumption
  exact ((mdifferentiableAt_totalSpace_iff I
    (fun q ↦ TotalSpace.mk' ℝ q (H.val q fun r ↦ ![v₀ q, v₁ q, v₂ q] r))).mp
    ((H.mdifferentiableAt p).continuousAlternatingMap_bundle_apply
      (v := fun r q ↦ ![v₀ q, v₁ q, v₂ q] r) hv)).2

private theorem mdifferentiableAt_threeForm_normalFrame [T2Space M] [I.Boundaryless]
    (H : SmoothForm I M ℝ 3) {p : M} {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    (a j k : Fin (Module.finrank ℝ (TangentSpace I p))) :
    MDifferentiableAt I 𝓘(ℝ) (fun q ↦ H.val q ![normalFrame (I := I) U a q,
      normalFrame (I := I) U j q, normalFrame (I := I) U k q]) p :=
  mdifferentiableAt_threeForm_apply H (mdifferentiableAt_normalFrame (I := I) hU a)
    (mdifferentiableAt_normalFrame (I := I) hU j) (mdifferentiableAt_normalFrame (I := I) hU k)

private def normalFrameOrthonormalBasis {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) [Nonempty (Fin (Module.finrank ℝ (TangentSpace I p)))]
    {q : M} (hq : q ∈ riemannianExp I M p '' U) :
    OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ (TangentSpace I q) :=
  let hv := hU.orthonormal_normalOrthonormalFrame (stdOrthonormalBasis ℝ (TangentSpace I p)) hq
  (basisOfOrthonormalOfCardEqFinrank hv
    (by simp [(tangentSpaceCastModel I q).toLinearEquiv.finrank_eq,
      (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq])).toOrthonormalBasis
    (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hv)

private theorem normalFrameOrthonormalBasis_apply {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) [Nonempty (Fin (Module.finrank ℝ (TangentSpace I p)))]
    {q : M} (hq : q ∈ riemannianExp I M p '' U)
    (i : Fin (Module.finrank ℝ (TangentSpace I p))) :
    normalFrameOrthonormalBasis (I := I) hU hq i = normalFrame (I := I) U i q := by
  simp [normalFrameOrthonormalBasis, normalFrame, coe_basisOfOrthonormalOfCardEqFinrank]

private theorem threeFormNormSq_eventuallyEq_normalFrame [T2Space M] [I.Boundaryless]
    (H : SmoothForm I M ℝ 3) {p : M} {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U) :
    threeFormNormSq I H =ᶠ[𝓝 p] fun q ↦
      (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, H.val q ![normalFrame (I := I) U i q,
        normalFrame (I := I) U j q, normalFrame (I := I) U k q] ^ 2 := by
  by_cases hdim : 0 < Module.finrank ℝ (TangentSpace I p)
  · have : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) := ⟨⟨0, hdim⟩⟩
    filter_upwards [hU.isOpen_image.mem_nhds hU.self_mem_image] with q hq
    rw [threeFormNormSq_eq_sum I H q (normalFrameOrthonormalBasis (I := I) hU hq)]
    simp only [normalFrameOrthonormalBasis_apply]
  · push Not at hdim
    have h0 : Module.finrank ℝ (TangentSpace I p) = 0 := Nat.eq_zero_of_le_zero hdim
    filter_upwards with q
    have hq0 : Module.finrank ℝ (TangentSpace I q) = 0 := by
      rw [(tangentSpaceCastModel I q).toLinearEquiv.finrank_eq,
        ← (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq, h0]
    rw [threeFormNormSq_eq_sum I H q (stdOrthonormalBasis ℝ (TangentSpace I q))]; simp [h0, hq0]

/-- On a Riemannian manifold without boundary, the pointwise squared norm $|H|^2$ of a smooth
$3$-form $H \in \Omega^3(M)$ is differentiable everywhere on $M$. -/
theorem mdifferentiableAt_threeFormNormSq [T2Space M] [I.Boundaryless]
    (H : SmoothForm I M ℝ 3) (p : M) : MDifferentiableAt I 𝓘(ℝ) (threeFormNormSq I H) p := by
  let U := Metric.ball (0 : TangentSpace I p)
    (exists_isNormalDomain_ball (I := I) (M := M) p).choose
  let hU : IsNormalDomain I M p U :=
    (exists_isNormalDomain_ball (I := I) (M := M) p).choose_spec.2
  refine (mdifferentiableAt_const (c := (1 / 6 : ℝ)).mul
    (MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦
      MDifferentiableAt.sum (t := Finset.univ) fun j _ ↦
        MDifferentiableAt.sum (t := Finset.univ) fun k _ ↦
          (mdifferentiableAt_threeForm_normalFrame (I := I) H hU i j k).pow 2)
    ).congr_of_eventuallyEq ?_
  filter_upwards [threeFormNormSq_eventuallyEq_normalFrame (I := I) H hU] with q hq
  rw [hq]; simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) (p : M)
    (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (f i) p) :
    mvfderiv I (∑ i ∈ s, f i) p = ∑ i ∈ s, mvfderiv I (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      mvfderiv_add (hf a (Finset.mem_insert_self a s))
        (MDifferentiableAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_mul_const_right {f : M → ℝ} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f p) (c : ℝ) (v : TangentSpace I p) :
    mvfderiv I (fun q ↦ f q * c) p v = mvfderiv I f p v * c := by
  rw [show (fun q ↦ f q * c) = f * fun _ ↦ c from rfl, mvfderiv_mul hf mdifferentiableAt_const]
  simp only [smul_apply, mvfderiv_const, smul_zero, zero_add, smul_eq_mul, mul_comm]

private theorem normalFrame_deriv_identities [T2Space M] [I.Boundaryless]
    (H : SmoothForm I M ℝ 3) {p : M} {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I p); let e := normalFrame (I := I) U
    let dH (w : TangentSpace I p) (a j k) : ℝ :=
      mvfderiv I (fun q ↦ H.val q ![e a q, e j q, e k q]) p w
    (∀ i j, VectorField.mlieBracket I (e i) (e j) p = 0) ∧
    (∀ w a j k, dH w j a k = -dH w a j k) ∧ (∀ w a j k, dH w a k j = -dH w a j k) ∧
    (∀ w a j k, dH w k j a = -dH w a j k) ∧
    (∀ a j k, H.val p ![b j, b a, b k] = -H.val p ![b a, b j, b k]) ∧
    (∀ a j k, H.val p ![b a, b k, b j] = -H.val p ![b a, b j, b k]) ∧
    (∀ a j k, H.val p ![b k, b a, b j] = H.val p ![b a, b j, b k]) ∧
    (TauCeti.mextDerivₗ I 3 H = 0 →
      ∀ r a j k, dH (b r) a j k - dH (b a) r j k + dH (b j) r a k - dH (b k) r a j = 0) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := CovariantDerivative.leviCivitaConnection I M
  have ht : cov.torsion = 0 := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I
  let b := stdOrthonormalBasis ℝ (TangentSpace I p); let e := normalFrame (I := I) U
  let dH (w : TangentSpace I p) (a j k) : ℝ :=
    mvfderiv I (fun q ↦ H.val q ![e a q, e j q, e k q]) p w
  have he_self (i) : e i p = b i := hU.normalOrthonormalFrame_self b i
  have he_cov (i) : cov (e i) p = 0 := hU.leviCivitaConnection_normalOrthonormalFrame_self b i
  have hlie_ee (i j) : VectorField.mlieBracket I (e i) (e j) p = 0 := by
    have htf := (CovariantDerivative.isTorsionFree_iff cov).mp
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr ht)
      (mdifferentiableAt_normalFrame (I := I) hU i) (mdifferentiableAt_normalFrame (I := I) hU j)
    rw [← htf, he_cov, he_cov, zero_apply, zero_apply, sub_zero]
  have hdH01 (w a j k) : dH w j a k = -dH w a j k := by
    dsimp only [dH]; rw [show (fun q ↦ H.val q ![e j q, e a q, e k q]) =
      -fun q ↦ H.val q ![e a q, e j q, e k q] from funext fun q ↦ altMap3_swap01 (H.val q) _ _ _,
      mvfderiv_neg, neg_apply]
  have hdH12 (w a j k) : dH w a k j = -dH w a j k := by
    dsimp only [dH]; rw [show (fun q ↦ H.val q ![e a q, e k q, e j q]) =
      -fun q ↦ H.val q ![e a q, e j q, e k q] from funext fun q ↦ altMap3_swap12 (H.val q) _ _ _,
      mvfderiv_neg, neg_apply]
  refine ⟨hlie_ee, hdH01, hdH12, fun w a j k ↦ by
      have h1 := hdH01 w j k a; have h2 := hdH12 w j a k; have h3 := hdH01 w a j k; linarith,
    fun a j k ↦ altMap3_swap01 (H.val p) _ _ _, fun a j k ↦ altMap3_swap12 (H.val p) _ _ _,
    fun a j k ↦ by
      rw [altMap3_swap01 (H.val p) (b a) (b k) (b j), altMap3_swap12 (H.val p) (b a) (b j) (b k)]
      ring,
    fun hclosed r a j k ↦ ?_⟩
  have h0 : TauCeti.mextDeriv H.val p (![e r, e a, e j, e k] · p) = 0 := by
    rw [← TauCeti.mextDerivₗ_apply I 3 H, hclosed]; rfl
  rw [TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero (H.mdifferentiableAt p)
    (fun s ↦ by fin_cases s <;> exact mdifferentiableAt_normalFrame (I := I) hU _)
    (fun s t ↦ by fin_cases s <;> fin_cases t <;> exact hlie_ee _ _), Fin.sum_univ_four] at h0
  have hrem (s : Fin 4) : (fun q ↦ H.val q (s.removeNth (![e r, e a, e j, e k] · q))) =
      fun q ↦ H.val q ![e (s.removeNth ![r, a, j, k] 0) q,
        e (s.removeNth ![r, a, j, k] 1) q, e (s.removeNth ![r, a, j, k] 2) q] := by
    funext q; congr 1; ext t; fin_cases s <;> fin_cases t <;> rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, Even.neg_one_pow (by decide : Even 2), show (3 : Fin 4).val = 3 from rfl,
    Odd.neg_one_pow (by decide : Odd 3), Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, hrem,
    show ((0 : Fin 4).removeNth ![r, a, j, k]) = ![a, j, k] by ext t; fin_cases t <;> rfl,
    show ((1 : Fin 4).removeNth ![r, a, j, k]) = ![r, j, k] by ext t; fin_cases t <;> rfl,
    show ((2 : Fin 4).removeNth ![r, a, j, k]) = ![r, a, k] by ext t; fin_cases t <;> rfl,
    show ((3 : Fin 4).removeNth ![r, a, j, k]) = ![r, a, j] by ext t; fin_cases t <;> rfl,
    show (![e r, e a, e j, e k] : Fin 4 → _) 2 p = b j from he_self j,
    show (![e r, e a, e j, e k] : Fin 4 → _) 3 p = b k from he_self k, he_self] at h0
  dsimp only [dH]; linear_combination h0

private theorem fin_append_comp {α β : Type*} {a b : ℕ} (f : α → β)
    (u : Fin a → α) (v : Fin b → α) (x : Fin (a + b)) :
    Fin.append (f ∘ u) (f ∘ v) x = f (Fin.append u v x) :=
  Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) x

private theorem dualBasis_orthonormal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) :
    LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b.toBasis = b.toBasis := by
  ext u; refine InnerProductSpace.ext_inner_right_basis b.toBasis fun r ↦ ?_
  simp [Module.Basis.inner_dualBasis_left, b.inner_eq_ite]

private theorem codifferential_normalFrame_apply [T2Space M] [I.Boundaryless] {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hm : 2 + 1 + l = m)
    (H : SmoothForm I M ℝ 3) {p : M} {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    (j k : Fin (Module.finrank ℝ (TangentSpace I p))) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I p)
    let e := normalFrame (I := I) U
    (SmoothForm.codifferential o hm H).val p ![b j, b k] =
      -∑ i, mvfderiv I (fun q ↦ H.val q ![e i q, e j q, e k q]) p (b i) := by
  intro b e; let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ := o.fact_finrank_tangentSpace p
  have hdim_eq : Module.finrank ℝ (TangentSpace I p) = m := (o.fact_finrank_tangentSpace p).out
  have : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have he_diff := mdifferentiableAt_normalFrame (I := I) hU
  have hdH_diff := mdifferentiableAt_threeForm_normalFrame (I := I) H hU
  obtain ⟨hlie_ee, hdH_swap01, hdH_swap12, _, _⟩ := normalFrame_deriv_identities (I := I) H hU
  have he_smooth (i) := hU.contMDiffOn_normalOrthonormalFrame b i
  have he_self (i) : e i p = b i := hU.normalOrthonormalFrame_self b i
  let bq {q : M} (hq : q ∈ riemannianExp I M p '' U) :=
    normalFrameOrthonormalBasis (I := I) hU hq
  have hbq_apply {q : M} (hq : q ∈ riemannianExp I M p '' U) (i) : bq hq i = e i q :=
    normalFrameOrthonormalBasis_apply (I := I) hU hq i
  let dH (w : TangentSpace I p) (a c d) : ℝ :=
    mvfderiv I (fun q ↦ H.val q ![e a q, e c q, e d q]) p w
  have hlk : l + 1 + 2 = m := by omega
  let D3 (w : TangentSpace I p) : TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ :=
    TauCeti.alternatingFormEquiv (TangentSpace I p) 3
      (∑ s : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I p))) 3,
        dH w (Set.powersetCard.ofFinEmbEquiv.symm s 0) (Set.powersetCard.ofFinEmbEquiv.symm s 1)
          (Set.powersetCard.ofFinEmbEquiv.symm s 2) • (b.exteriorPower 3 s))
  have hD3_apply (w : TangentSpace I p) (a c d) : D3 w ![b a, b c, b d] = dH w a c d := by
    refine alt3_eq_of_lt (fun a' c' d' ↦ D3 w ![b a', b c', b d']) (dH w)
      (fun a' c' d' ↦ altMap3_swap01 (D3 w) _ _ _) (fun a' c' d' ↦ altMap3_swap12 (D3 w) _ _ _)
      (hdH_swap01 w) (hdH_swap12 w) (fun {a' c' d'} h1 h2 ↦ ?_) a c d
    let s0 : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I p))) 3 :=
      Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono ![a', c', d']
        (Fin.strictMono_iff_lt_succ.2 fun m ↦ by fin_cases m; exacts [h1, h2]))
    have hs0 : (Set.powersetCard.ofFinEmbEquiv.symm s0 : Fin 3 → _) = ![a', c', d'] := by
      simp only [s0, Equiv.symm_apply_apply]; ext m; fin_cases m <;> rfl
    have hfam : exteriorPower.ιMulti ℝ 3 (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s0) =
        b.exteriorPower 3 s0 := by
      rw [← OrthonormalBasis.coe_toBasis (b.exteriorPower 3),
        OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]; rfl
    rw [show (![b a', b c', b d'] : Fin 3 → TangentSpace I p) =
        b ∘ Set.powersetCard.ofFinEmbEquiv.symm s0 by rw [hs0]; ext m; fin_cases m <;> rfl]
    dsimp only [D3]; rw [TauCeti.alternatingFormEquiv_apply, sum_inner, hfam]
    simp_rw [real_inner_smul_left, (b.exteriorPower 3).inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs0]; rfl
  have hstar_deriv (i : Fin _) (g : Fin l → Fin _) :
      mvfderiv I (fun q ↦ (SmoothForm.hodgeStar o hm H).val q (fun c ↦ e (g c) q)) p (b i) =
        (o.orientationAt p).formHodgeStar (hm.trans hdim_eq.symm)
          (D3 (b i)) (fun c ↦ b (g c)) := by
    have hconn : IsConnected (riemannianExp I M p '' U) :=
      (hU.starConvex.isPathConnected hU.zero_mem).isConnected.image _ fun x hx ↦
        ((hU.isLocalDiffeomorphOn ⟨x, hx⟩).mdifferentiableAt (by simp)
          ).continuousAt.continuousWithinAt
    let idx (s : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I p))) 3) :
        Fin m → Fin (Module.finrank ℝ (TangentSpace I p)) :=
      Fin.append (fun c ↦ Set.powersetCard.ofFinEmbEquiv.symm s c) g ∘ finCongr hm.symm
    have hidx_cast (s : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I p))) 3)
        (hcast : m = 2 + 1 + l) (c : Fin m) :
        Fin.append (fun a ↦ Set.powersetCard.ofFinEmbEquiv.symm s a) g (Fin.cast hcast c) =
          idx s c := rfl
    have hexp {q : M} (hq : q ∈ riemannianExp I M p '' U) :
        (SmoothForm.hodgeStar o hm H).val q (fun c ↦ e (g c) q) =
          ∑ s : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I p))) 3,
            H.val q ![e (Set.powersetCard.ofFinEmbEquiv.symm s 0) q,
              e (Set.powersetCard.ofFinEmbEquiv.symm s 1) q,
              e (Set.powersetCard.ofFinEmbEquiv.symm s 2) q] *
            riemannianVolumeForm o q (fun c ↦ e (idx s c) q) := by
      let _ := o.fact_finrank_tangentSpace q
      rw [SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply,
        _root_.Orientation.formHodgeStar_apply_eq_sum (o.orientationAt q)
          (hm.trans (o.fact_finrank_tangentSpace q).out.symm) (bq hq).toBasis]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h3 : (bq hq).toBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
          ![e (Set.powersetCard.ofFinEmbEquiv.symm s 0) q,
            e (Set.powersetCard.ofFinEmbEquiv.symm s 1) q,
            e (Set.powersetCard.ofFinEmbEquiv.symm s 2) q] := by
        ext c; fin_cases c <;> simp [bq, hbq_apply hq]
      rw [h3, dualBasis_orthonormal (bq hq), riemannianVolumeForm_apply]; congr 2; ext c
      have hfn : Fin.append (⇑(bq hq).toBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
          (fun c ↦ e (g c) q) = Fin.append ((fun r ↦ e r q) ∘
          Set.powersetCard.ofFinEmbEquiv.symm s) ((fun r ↦ e r q) ∘ g) := by
        congr 1; ext a; simp [bq, hbq_apply hq]
      rw [Function.comp_apply, hfn, fin_append_comp (fun r ↦ e r q), hidx_cast]
    have hvol_const (s : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I p))) 3) :
        (fun q ↦ riemannianVolumeForm o q (fun c ↦ e (idx s c) q)) =ᶠ[𝓝 p]
        fun _ ↦ riemannianVolumeForm o p (fun c ↦ b (idx s c)) := by
      filter_upwards [hU.isOpen_image.mem_nhds hU.self_mem_image] with q hq
      by_cases hinj : Function.Injective (idx s)
      · have hcont : ContinuousOn (fun y ↦ riemannianVolumeForm o y (fun c ↦ e (idx s c) y))
            (riemannianExp I M p '' U) := fun y hy ↦ by
          have hvol := (TauCeti.isSmoothForm_riemannianVolumeForm (n := ∞) o).contMDiff y
          have heval := hvol.continuousAlternatingMap_bundle_apply
            (v := fun c z ↦ e (idx s c) z)
            (fun c ↦ (he_smooth (idx s c)).contMDiffAt (hU.isOpen_image.mem_nhds hy))
          exact (contMDiffAt_totalSpace_iff.mp heval).2.continuousAt.continuousWithinAt
        have hmem (y : M) (hy : y ∈ riemannianExp I M p '' U) :
            riemannianVolumeForm o y (fun c ↦ e (idx s c) y) ∈ ({1, -1} : Set ℝ) := by
          let hv := (hU.orthonormal_normalOrthonormalFrame b hy).comp (idx s) hinj
          let b_idx := (basisOfOrthonormalOfCardEqFinrank hv
            (by simp [(o.fact_finrank_tangentSpace y).out])).toOrthonormalBasis
            (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hv)
          have hb_idx : (b_idx : Fin m → TangentSpace I y) = fun c ↦ e (idx s c) y := by
            ext c; simp [b_idx, coe_basisOfOrthonormalOfCardEqFinrank]; rfl
          have habs := TauCeti.abs_riemannianVolumeForm_apply_orthonormal o y b_idx
          rw [hb_idx, abs_eq (by norm_num)] at habs; simpa using habs
        simpa only [he_self] using IsPreconnected.constant_of_mapsTo hconn.isPreconnected
          ((Set.finite_singleton (-1 : ℝ)).insert 1).isDiscrete hcont hmem hq hU.self_mem_image
      · simp only [Function.Injective, not_forall] at hinj; obtain ⟨c₁, c₂, heq, hne⟩ := hinj
        rw [(riemannianVolumeForm o q).map_eq_zero_of_eq _ (by simp [heq]) hne,
          (riemannianVolumeForm o p).map_eq_zero_of_eq _ (by simp [heq]) hne]
    let fs (s : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I p))) 3) (q : M) : ℝ :=
      H.val q ![e (Set.powersetCard.ofFinEmbEquiv.symm s 0) q,
        e (Set.powersetCard.ofFinEmbEquiv.symm s 1) q,
        e (Set.powersetCard.ofFinEmbEquiv.symm s 2) q] *
      riemannianVolumeForm o p (fun c ↦ b (idx s c))
    have hev : (fun q ↦ (SmoothForm.hodgeStar o hm H).val q (fun c ↦ e (g c) q)) =ᶠ[𝓝 p]
        ∑ s, fs s := by
      filter_upwards [hU.isOpen_image.mem_nhds hU.self_mem_image,
        Filter.eventually_all.mpr hvol_const] with q hq hvc
      rw [hexp hq, Finset.sum_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hvc s]
    rw [hev.mvfderiv_eq,
      mvfderiv_finset_sum Finset.univ fs p fun s _ ↦ (hdH_diff _ _ _).mul mdifferentiableAt_const,
      _root_.Orientation.formHodgeStar_apply_eq_sum (o.orientationAt p)
        (hm.trans hdim_eq.symm) b.toBasis, sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mvfderiv_mul_const_right (hdH_diff _ _ _)]
    have h3 : b.toBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
        ![b (Set.powersetCard.ofFinEmbEquiv.symm s 0),
          b (Set.powersetCard.ofFinEmbEquiv.symm s 1),
          b (Set.powersetCard.ofFinEmbEquiv.symm s 2)] := by ext c; fin_cases c <;> rfl
    rw [h3, hD3_apply, dualBasis_orthonormal b, riemannianVolumeForm_apply]; congr 2; ext c
    simp only [Function.comp_apply, OrthonormalBasis.coe_toBasis]
    rw [show (fun c ↦ b (g c)) = (fun r ↦ b r) ∘ g from rfl,
      fin_append_comp (fun r ↦ b r), hidx_cast]
  let rhs : TangentSpace I p [⋀^Fin (l + 1)]→L[ℝ] ℝ :=
    ∑ i, ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 1 + l = l + 1))
      ((TauCeti.alternatingFormEquiv (TangentSpace I p) 1
          (exteriorPower.ιMulti ℝ 1 ![b i])).wedge
        ((o.orientationAt p).formHodgeStar (hm.trans hdim_eq.symm) (D3 (b i))))
  have hd_star : TauCeti.mextDeriv (SmoothForm.hodgeStar o hm H).val p = rhs := by
    ext w; refine DFunLike.congr_fun (b.toBasis.ext_alternating
      (f := (TauCeti.mextDeriv (SmoothForm.hodgeStar o hm H).val p).toAlternatingMap)
      (g := rhs.toAlternatingMap) fun g _ ↦ ?_) w
    change TauCeti.mextDeriv (SmoothForm.hodgeStar o hm H).val p (fun c ↦ b (g c)) =
      rhs (fun c ↦ b (g c))
    have hlhs : TauCeti.mextDeriv (SmoothForm.hodgeStar o hm H).val p (fun c ↦ b (g c)) =
        ∑ c : Fin (l + 1), (-1 : ℝ) ^ (c : ℕ) * mvfderiv I (fun y ↦
          (SmoothForm.hodgeStar o hm H).val y (c.removeNth (fun a ↦ e (g a) y))) p (b (g c)) := by
      rw [show (fun c ↦ b (g c)) = ((fun c ↦ e (g c)) · p) from
          funext fun c ↦ (he_self (g c)).symm,
        TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero
          ((SmoothForm.hodgeStar o hm H).mdifferentiableAt p)
          (fun c ↦ he_diff (g c)) (fun c₁ c₂ ↦ hlie_ee (g c₁) (g c₂))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      exact congrArg (fun u : TangentSpace I p ↦ (-1 : ℝ) ^ (c : ℕ) *
        mvfderiv I (fun y ↦ (SmoothForm.hodgeStar o hm H).val y
          (c.removeNth (fun a ↦ e (g a) y))) p u) (he_self (g c))
    rw [hlhs]; simp only [rhs, sum_apply,
      ContinuousAlternatingMap.domDomCongr_apply]
    have hwedge_eval (i) :
        ((TauCeti.alternatingFormEquiv (TangentSpace I p) 1
            (exteriorPower.ιMulti ℝ 1 ![b i])).wedge
          ((o.orientationAt p).formHodgeStar (hm.trans hdim_eq.symm) (D3 (b i))))
            ((fun c ↦ b (g c)) ∘ finCongr (by omega : 1 + l = l + 1)) =
          ∑ c : Fin (l + 1), (-1 : ℝ) ^ (c : ℕ) * (if i = g c then 1 else 0) *
            (o.orientationAt p).formHodgeStar (hm.trans hdim_eq.symm) (D3 (b i))
              (c.removeNth fun a ↦ b (g a)) := by
      let ψ := (o.orientationAt p).formHodgeStar (hm.trans hdim_eq.symm) (D3 (b i))
      let ep : Equiv.Perm (Fin (1 + l)) ≃ Fin (l + 1) × Equiv.Perm (Fin l) :=
        (Equiv.permCongr (finCongr (by omega : 1 + l = l + 1))).trans Equiv.Perm.decomposeFin
      let σ : Fin (l + 1) → Equiv.Perm (Fin l) := Fin.cases 1 Fin.cycleRange
      let bg := (fun d ↦ b (g d)) ∘ finCongr (by omega : 1 + l = l + 1)
      rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
        smul_eq_mul, ← ep.symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [ContinuousLinearMap.mul_apply', Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hterm_τ (τ : Equiv.Perm (Fin l)) :
          (((1 : ℕ).factorial : ℝ) * (l.factorial : ℝ))⁻¹ * (Equiv.Perm.sign (ep.symm (c, τ)) •
            ((TauCeti.alternatingFormEquiv (TangentSpace I p) 1 (exteriorPower.ιMulti ℝ 1 ![b i]))
              (fun a ↦ bg (ep.symm (c, τ) (Fin.castAdd l a))) *
            ψ (fun a ↦ bg (ep.symm (c, τ) (Fin.natAdd 1 a))))) = (l.factorial : ℝ)⁻¹ *
            ((-1 : ℝ) ^ (c : ℕ) * (if i = g c then 1 else 0) *
              ψ (c.removeNth fun a ↦ b (g a))) := by
        have h0 : TauCeti.alternatingFormEquiv (TangentSpace I p) 1
            (exteriorPower.ιMulti ℝ 1 ![b i])
            (fun a ↦ bg (ep.symm (c, τ) (Fin.castAdd l a))) = if i = g c then 1 else 0 := by
          rw [TauCeti.alternatingFormEquiv_ιMulti_apply, Matrix.det_unique, Matrix.of_apply]
          have hidx0 : (finCongr (by omega : 1 + l = l + 1))
              ((ep.symm (c, τ)) (Fin.castAdd l 0)) = c := by
            simp only [ep, Equiv.symm_trans_apply, Equiv.permCongr_symm_apply, finCongr_symm,
              finCongr_apply, show Fin.cast (by omega : 1 + l = l + 1) (Fin.castAdd l 0) = 0
                from rfl, Equiv.Perm.decomposeFin_symm_apply_zero]; rfl
          have ha0 : (default : Fin 1) = 0 := rfl
          simp only [bg, Function.comp_apply, ha0, hidx0, Matrix.cons_val_zero, b.inner_eq_ite]
        have hrest : (fun a ↦ bg (ep.symm (c, τ) (Fin.natAdd 1 a))) =
            (c.removeNth fun a ↦ b (g a)) ∘ (σ c * τ) := by
          ext a; simp only [bg, Function.comp_apply, ep, Equiv.symm_trans_apply,
            Equiv.permCongr_symm_apply, finCongr_symm, finCongr_apply, Fin.cast_natAdd,
            Fin.removeNth, Equiv.Perm.mul_apply]
          congr 2; cases c using Fin.cases with
          | zero => simp [σ]
          | succ i' => simp [σ, Fin.succAbove_cycleRange]
        have hsign : Equiv.Perm.sign (ep.symm (c, τ)) =
            (-1 : ℤˣ) ^ (c : ℕ) * Equiv.Perm.sign (σ c * τ) := by
          simp only [ep, Equiv.symm_trans_apply, Equiv.permCongr_symm, Equiv.Perm.sign_permCongr,
            Equiv.Perm.decomposeFin.symm_sign, map_mul]
          cases c using Fin.cases with
          | zero => simp [σ]
          | succ i' =>
            simp only [σ, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, pow_succ',
              Fin.sign_cycleRange, ← mul_assoc, mul_assoc (-1 : ℤˣ), ← pow_add,
              show (i' : ℕ) + (i' : ℕ) = 2 * (i' : ℕ) by omega, pow_mul,
              show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, mul_one]
        have hψ : ψ ((c.removeNth fun a ↦ b (g a)) ∘ ⇑(σ c * τ)) =
            Equiv.Perm.sign (σ c * τ) • ψ (c.removeNth fun a ↦ b (g a)) :=
          ψ.toAlternatingMap.map_perm (c.removeNth fun a ↦ b (g a)) (σ c * τ)
        have hsq : ((Equiv.Perm.sign (σ c * τ) : ℤ) : ℝ) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign (σ c * τ)) with h | h <;>
            rw [h] <;> norm_num
        rw [h0, hrest, hψ, hsign]
        simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Nat.factorial_one, Nat.cast_one, one_mul]
        linear_combination ((l.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (c : ℕ) *
          (if i = g c then 1 else 0) * ψ (c.removeNth fun a ↦ b (g a)))) * hsq
      rw [Finset.sum_congr rfl fun τ _ ↦ hterm_τ τ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l) : (l.factorial : ℝ) ≠ 0),
        one_mul]
    simp_rw [hwedge_eval]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]; congr 1; exact hstar_deriv (g c) (fun a ↦ g (c.succAbove a))
  dsimp only [rhs] at hd_star
  rw [SmoothForm.codifferential_apply o hm hlk H, Submodule.coe_smul, Pi.smul_apply,
    SmoothForm.coe_hodgeStar, TauCeti.mextDerivₗ_apply, TauCeti.RoughForm.hodgeStar_apply,
    hd_star, map_sum, Finset.smul_sum]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hterm (i) : (-1 : ℝ) ^ (m * (2 + 2) + 1) * ((o.orientationAt p).formHodgeStar
      (hlk.trans hdim_eq.symm) (ContinuousAlternatingMap.domDomCongr
        (finCongr (by omega : 1 + l = l + 1)) ((TauCeti.alternatingFormEquiv (TangentSpace I p) 1
          (exteriorPower.ιMulti ℝ 1 ![b i])).wedge ((o.orientationAt p).formHodgeStar
            (hm.trans hdim_eq.symm) (D3 (b i)))))) ![b j, b k] = -dH (b i) i j k := by
    have hcur := curryLeft_eq_smul_formHodgeStar_wedge_formHodgeStar (o.orientationAt p)
      (hm.trans hdim_eq.symm) (hlk.trans hdim_eq.symm) (b i) (D3 (b i))
    have hsign1 : (-1 : ℝ) ^ (m * (2 + 2) + 1) = -1 := by
      rw [pow_add, pow_one, Even.neg_one_pow ⟨m * 2, by ring⟩]; ring
    rw [Even.neg_one_pow ⟨Module.finrank ℝ (TangentSpace I p), by ring⟩, one_smul] at hcur
    rw [hsign1, ← hcur, ContinuousAlternatingMap.curryLeft_apply_apply,
      show Matrix.vecCons (b i) ![b j, b k] = ![b i, b j, b k] by ext r; fin_cases r <;> rfl,
      hD3_apply]; ring
  simp_rw [hterm, Finset.sum_neg_distrib]; dsimp only [dH]

/-- **Coordinate-free three-form differential and codifferential identity on a normal domain**:
on a Riemannian manifold without boundary, for a closed smooth $3$-form $H \in \Omega^3(M)$
($dH = 0$) and any normal domain $U \subseteq T_p M$ at $p \in M$ with normal orthonormal frame
$(e_i)$,
$$\sum_r \langle b_r, v \rangle \sum_i d(H^2(e_r, e_i))_p(b_i) - \frac{1}{2}\,d|H|^2_p(v)
  = -\langle d^* H, \iota_v H \rangle_p$$
for every $v \in T_p M$, where $b_i = e_i(p)$ is the standard orthonormal basis of $T_p M$. -/
theorem mvfderiv_threeFormNormSq_eq_two_mul_inner_codifferential_of_isNormalDomain
    [T2Space M] [I.Boundaryless] {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hm : 2 + 1 + l = m)
    (H : SmoothForm I M ℝ 3) (hclosed : TauCeti.mextDerivₗ I 3 H = 0)
    {p : M} {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    (v : TangentSpace I p) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I p)
    let e := normalOrthonormalFrame I M p U b
    ∑ r, inner ℝ (b r) v * ∑ i,
      mvfderiv I (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) p (b i) -
      (1 / 2 : ℝ) * mvfderiv I (threeFormNormSq I H) p v =
      -TauCeti.alternatingFormInner (TangentSpace I p) 2
        ((SmoothForm.codifferential o hm H).val p)
        (ContinuousAlternatingMap.curryLeft (H.val p) v) := by
  intro b e
  have : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) :=
    ⟨⟨0, by have := (o.fact_finrank_tangentSpace p).out; omega⟩⟩
  have hdH_diff (a j k) :
      MDifferentiableAt I 𝓘(ℝ) (fun q ↦ H.val q ![e a q, e j q, e k q]) p :=
    mdifferentiableAt_threeForm_normalFrame (I := I) H hU a j k
  have hev_normSq := threeFormNormSq_eventuallyEq_normalFrame (I := I) H hU
  obtain ⟨_, _, _, _, hH_swap01, _, hH_cycle, hdH_closed⟩ :=
    normalFrame_deriv_identities (I := I) H hU
  have he_self (i) : e i p = b i := hU.normalOrthonormalFrame_self b i
  let dH (w : TangentSpace I p) (a j k) : ℝ :=
    mvfderiv I (fun q ↦ H.val q ![e a q, e j q, e k q]) p w
  have hv_exp : v = ∑ r, inner ℝ (b r) v • b r := (b.sum_repr' v).symm
  have hlin_sum (L : TangentSpace I p →L[ℝ] ℝ) : ∑ r, inner ℝ (b r) v * L (b r) = L v := by
    conv_rhs => rw [hv_exp, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul]
  have hd_normSq : mvfderiv I (threeFormNormSq I H) p v =
      ∑ r, inner ℝ (b r) v * ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b i) r j k := by
    let ι := Fin (Module.finrank ℝ (TangentSpace I p))
    let ft (t : ι × ι × ι) (q : M) : ℝ := H.val q ![e t.1 q, e t.2.1 q, e t.2.2 q] ^ 2
    have hterm_diff (t : ι × ι × ι) : MDifferentiableAt I 𝓘(ℝ) (ft t) p :=
      (hdH_diff t.1 t.2.1 t.2.2).pow 2
    have hev' : threeFormNormSq I H =ᶠ[𝓝 p] fun q ↦ (∑ t, ft t) q * (1 / 6 : ℝ) := by
      filter_upwards [hev_normSq] with q hq
      rw [hq, Finset.sum_apply, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      dsimp only [ft, e, normalFrame]; ring
    rw [hev'.mvfderiv_eq, mvfderiv_mul_const_right (MDifferentiableAt.sum fun t _ ↦ hterm_diff t),
      mvfderiv_finset_sum Finset.univ ft p fun t _ ↦ hterm_diff t, sum_apply]
    have hterm_d (t : ι × ι × ι) : mvfderiv I (ft t) p v =
        2 * (H.val p ![b t.1, b t.2.1, b t.2.2] * dH v t.1 t.2.1 t.2.2) := by
      rw [show ft t = (fun q ↦ H.val q ![e t.1 q, e t.2.1 q, e t.2.2 q]) *
          fun q ↦ H.val q ![e t.1 q, e t.2.1 q, e t.2.2 q] by ext q; simp [ft, sq],
        mvfderiv_mul (hdH_diff t.1 t.2.1 t.2.2) (hdH_diff t.1 t.2.1 t.2.2)]
      simp only [add_apply, smul_apply, smul_eq_mul, he_self, dH]; ring
    simp_rw [hterm_d, ← Finset.mul_sum, Fintype.sum_prod_type]
    have hdH_lin (i j k) : dH v i j k = ∑ r, inner ℝ (b r) v * dH (b r) i j k :=
      (hlin_sum (mvfderiv I (fun q ↦ H.val q ![e i q, e j q, e k q]) p)).symm
    have h0 : ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH v i j k =
        ∑ r, inner ℝ (b r) v * ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b r) i j k := by
      have hsub (i j k) : H.val p ![b i, b j, b k] * dH v i j k =
          ∑ r, inner ℝ (b r) v * (H.val p ![b i, b j, b k] * dH (b r) i j k) := by
        rw [hdH_lin, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hsub]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm,
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by simp_rw [← Finset.mul_sum]
    have hcyc : ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH v i j k =
        3 * ∑ r, inner ℝ (b r) v * ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b i) r j k := by
      have hpt (r i j k) : H.val p ![b i, b j, b k] * dH (b r) i j k =
          H.val p ![b i, b j, b k] * dH (b i) r j k - H.val p ![b i, b j, b k] * dH (b j) r i k +
            H.val p ![b i, b j, b k] * dH (b k) r i j := by
        have h1 : dH (b r) i j k - dH (b i) r j k + dH (b j) r i k - dH (b k) r i j = 0 :=
          hdH_closed hclosed r i j k
        linear_combination H.val p ![b i, b j, b k] * h1
      have hterm1 (r) : ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b j) r i k =
          -∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b i) r j k := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hH_swap01 j i k]; ring
      have hterm2 (r) : ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b k) r i j =
          ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b i) r j k := by
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [← hH_cycle i j k]
      rw [h0, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_left_comm 3 (inner ℝ (b r) v) _]; congr 1
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hterm1, hterm2]; ring
    rw [hcyc]; ring
  have hd_circ (r i) : mvfderiv I (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) p (b i) =
      (1 / 2 : ℝ) * ∑ j, ∑ k,
        (dH (b i) r j k * H.val p ![b i, b j, b k] +
          H.val p ![b r, b j, b k] * dH (b i) i j k) := by
    let f (j k : _) (q : M) : ℝ := H.val q ![e r q, e j q, e k q] * H.val q ![e i q, e j q, e k q]
    have hdf (j k) : MDifferentiableAt I 𝓘(ℝ) (f j k) p := (hdH_diff r j k).mul (hdH_diff i j k)
    have hcirc_ev : (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) =ᶠ[𝓝 p]
        fun q ↦ (∑ j, ∑ k, f j k) q * (1 / 2 : ℝ) := by
      filter_upwards [hU.isOpen_image.mem_nhds hU.self_mem_image] with q hq
      rw [threeFormCircProd_eq_sum I H q (normalFrameOrthonormalBasis (I := I) hU hq)]
      simp only [f, normalFrameOrthonormalBasis_apply (I := I) hU hq, Finset.sum_apply]
      dsimp only [e, normalFrame]; ring
    rw [hcirc_ev.mvfderiv_eq, mvfderiv_mul_const_right (MDifferentiableAt.sum (t := Finset.univ)
        fun j _ ↦ MDifferentiableAt.sum (t := Finset.univ) fun k _ ↦ hdf j k),
      mvfderiv_finset_sum Finset.univ _ p fun j _ ↦
        MDifferentiableAt.sum (t := Finset.univ) fun k _ ↦ hdf j k, sum_apply, mul_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mvfderiv_finset_sum Finset.univ (f j) p fun k _ ↦ hdf j k, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show f j k = (fun q ↦ H.val q ![e r q, e j q, e k q]) *
        fun q ↦ H.val q ![e i q, e j q, e k q] from rfl,
      mvfderiv_mul (hdH_diff r j k) (hdH_diff i j k)]
    simp only [add_apply, smul_apply, smul_eq_mul, he_self, dH]; ring
  have hcodiff_inner : TauCeti.alternatingFormInner (TangentSpace I p) 2
        ((SmoothForm.codifferential o hm H).val p)
        (ContinuousAlternatingMap.curryLeft (H.val p) v) = -(1 / 2 : ℝ) * ∑ r, inner ℝ (b r) v *
        ∑ i, ∑ j, ∑ k, H.val p ![b r, b j, b k] * dH (b i) i j k := by
    rw [alternatingFormInner_two_eq_sum b]
    have hcodiff_apply (j k) : (SmoothForm.codifferential o hm H).val p ![b j, b k] =
        -∑ i, dH (b i) i j k := codifferential_normalFrame_apply o hm H hU j k
    have hval (j k) : ContinuousAlternatingMap.curryLeft (H.val p) v ![b j, b k] =
        ∑ r, inner ℝ (b r) v * H.val p ![b r, b j, b k] := by
      have hlin (u : TangentSpace I p) :
          H.val p ![u, b j, b k] = (H.val p).curryLeft u ![b j, b k] :=
        (ContinuousAlternatingMap.curryLeft_apply_apply ..).symm
      conv_lhs => rw [ContinuousAlternatingMap.curryLeft_apply_apply,
        show Matrix.vecCons v ![b j, b k] = ![v, b j, b k] by ext m; fin_cases m <;> rfl, hv_exp]
      simp_rw [hlin, map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul]
    have hsum : ∑ j, ∑ k, (SmoothForm.codifferential o hm H).val p ![b j, b k] *
          ContinuousAlternatingMap.curryLeft (H.val p) v ![b j, b k] =
        -∑ r, inner ℝ (b r) v * ∑ i, ∑ j, ∑ k, H.val p ![b r, b j, b k] * dH (b i) i j k := by
      have h1 (j k) : (SmoothForm.codifferential o hm H).val p ![b j, b k] *
            ContinuousAlternatingMap.curryLeft (H.val p) v ![b j, b k] =
          -∑ i, ∑ r, inner ℝ (b r) v * (H.val p ![b r, b j, b k] * dH (b i) i j k) := by
        rw [hcodiff_apply, hval, neg_mul, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have h2 (j) : ∑ k, ∑ i, ∑ r, inner ℝ (b r) v * (H.val p ![b r, b j, b k] * dH (b i) i j k) =
          ∑ r, ∑ i, ∑ k, inner ℝ (b r) v * (H.val p ![b r, b j, b k] * dH (b i) i j k) := by
        rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      simp_rw [h1, Finset.sum_neg_distrib]; congr 1
      rw [Finset.sum_congr rfl fun j _ ↦ h2 j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    rw [hsum]; ring
  have hsum_split : ∑ r, inner ℝ (b r) v * ∑ i,
      mvfderiv I (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) p (b i) =
      (1 / 2 : ℝ) * (∑ r, inner ℝ (b r) v *
        ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b i) r j k) +
      (1 / 2 : ℝ) * (∑ r, inner ℝ (b r) v *
        ∑ i, ∑ j, ∑ k, H.val p ![b r, b j, b k] * dH (b i) i j k) := by
    simp_rw [fun r ↦ show inner ℝ (b r) v * ∑ i,
        mvfderiv I (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) p (b i) =
        (1 / 2 : ℝ) * (inner ℝ (b r) v * ∑ i, ∑ j, ∑ k, H.val p ![b i, b j, b k] * dH (b i) r j k) +
        (1 / 2 : ℝ) * (inner ℝ (b r) v *
          ∑ i, ∑ j, ∑ k, H.val p ![b r, b j, b k] * dH (b i) i j k) by
      simp_rw [hd_circ, ← Finset.mul_sum, Finset.sum_add_distrib, mul_comm (dH _ _ _ _)]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_split, hd_normSq, hcodiff_inner]; ring

/-- **Coordinate-free three-form differential and codifferential identity**: on a Riemannian
manifold without boundary, for a closed smooth $3$-form $H \in \Omega^3(M)$ ($dH = 0$), the
divergence of the circular contraction $H^2$ in a normal orthonormal frame $(e_i)$ centered at
$p$ combines with the differential of $|H|^2$ and the codifferential $d^* H$ via
$$\sum_r \langle b_r, v \rangle \sum_i d(H^2(e_r, e_i))_p(b_i) - \frac{1}{2}\,d|H|^2_p(v)
  = -\langle d^* H, \iota_v H \rangle_p$$
for every $p \in M$ and $v \in T_p M$. -/
theorem mvfderiv_threeFormNormSq_eq_two_mul_inner_codifferential [T2Space M] [I.Boundaryless]
    {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (hm : 2 + 1 + l = m)
    (H : SmoothForm I M ℝ 3) (hclosed : TauCeti.mextDerivₗ I 3 H = 0)
    (p : M) (v : TangentSpace I p) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I p)
    let e := normalOrthonormalFrame I M p
      (Metric.ball 0 (exists_isNormalDomain_ball (I := I) (M := M) p).choose) b
    ∑ r, inner ℝ (b r) v * ∑ i,
      mvfderiv I (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) p (b i) -
      (1 / 2 : ℝ) * mvfderiv I (threeFormNormSq I H) p v =
      -TauCeti.alternatingFormInner (TangentSpace I p) 2
        ((SmoothForm.codifferential o hm H).val p)
        (ContinuousAlternatingMap.curryLeft (H.val p) v) :=
  mvfderiv_threeFormNormSq_eq_two_mul_inner_codifferential_of_isNormalDomain
    o hm H hclosed (exists_isNormalDomain_ball (I := I) (M := M) p).choose_spec.2 v

/-- Differentiability of the paired circular contraction `q ↦ threeFormCircProd I H q (σ q) (τ q)`
for vector fields `σ, τ` differentiable at `p`. -/
theorem mdifferentiableAt_threeFormCircProd [T2Space M] [I.Boundaryless]
    (H : SmoothForm I M ℝ 3) {p : M} {σ τ : Π q : M, TangentSpace I q}
    (hσ : MDiffAt (T% σ) p) (hτ : MDiffAt (T% τ) p) :
    MDifferentiableAt I 𝓘(ℝ) (fun q ↦ threeFormCircProd I H q (σ q) (τ q)) p := by
  let U := Metric.ball (0 : TangentSpace I p)
    (exists_isNormalDomain_ball (I := I) (M := M) p).choose
  let hU : IsNormalDomain I M p U :=
    (exists_isNormalDomain_ball (I := I) (M := M) p).choose_spec.2
  let e := normalFrame (I := I) U
  by_cases hdim : 0 < Module.finrank ℝ (TangentSpace I p)
  · have : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) := ⟨⟨0, hdim⟩⟩
    have hev : (fun q ↦ threeFormCircProd I H q (σ q) (τ q)) =ᶠ[𝓝 p] fun q ↦ (1 / 2 : ℝ) *
        ∑ j, ∑ k, H.val q ![σ q, e j q, e k q] * H.val q ![τ q, e j q, e k q] := by
      filter_upwards [hU.isOpen_image.mem_nhds hU.self_mem_image] with q hq
      rw [threeFormCircProd_eq_sum I H q (normalFrameOrthonormalBasis (I := I) hU hq)]
      simp only [e, normalFrameOrthonormalBasis_apply (I := I) hU hq]
    refine (mdifferentiableAt_const (c := (1 / 2 : ℝ)).mul
      (MDifferentiableAt.sum (t := Finset.univ) fun j _ ↦
        MDifferentiableAt.sum (t := Finset.univ) fun k _ ↦
          (mdifferentiableAt_threeForm_apply H hσ (mdifferentiableAt_normalFrame (I := I) hU j)
            (mdifferentiableAt_normalFrame (I := I) hU k)).mul
          (mdifferentiableAt_threeForm_apply H hτ (mdifferentiableAt_normalFrame (I := I) hU j)
            (mdifferentiableAt_normalFrame (I := I) hU k)))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq; rw [hq]; simp; rfl
  · push Not at hdim
    have h0 : Module.finrank ℝ (TangentSpace I p) = 0 := Nat.eq_zero_of_le_zero hdim
    refine (mdifferentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards with q
    have hq0 : Module.finrank ℝ (TangentSpace I q) = 0 := by
      rw [(tangentSpaceCastModel I q).toLinearEquiv.finrank_eq,
        ← (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq, h0]
    rw [threeFormCircProd_eq_sum I H q (stdOrthonormalBasis ℝ (TangentSpace I q))]; simp [hq0]

end NormalFrameDiff

end Manifold
