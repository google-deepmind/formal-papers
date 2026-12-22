module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CafureMatera

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.UltraproductZeroLocus
import TauCeti.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Data.Fintype.EquivFin

/-!
# Bounded-Degree Affine Algebraic Set Dichotomy over Finite Fields

This module proves the (under standard Lean axioms) uniform finite-field dichotomy for
bounded-degree
affine algebraic
sets (Bukh--Conlon): for every ambient dimension $m$, number of equations $r$, and total degree
bound $d$, there exists $C = C(m, r, d) \ge 1$ such that for every finite field $F$ of cardinality
$q = |F|$ and every family $P_0, \dots, P_{r - 1} \in F[X_0, \dots, X_{m - 1}]$ with
$\deg(P_j) \le d$, the common rational zero locus
$Z_F(P) = \{x \in F^m \mid \forall j,\, P_j(x) = 0\}$ satisfies either $|Z_F(P)| \le C$ or
$q \le C \cdot |Z_F(P)|$.

## Proof overview

By finite-field transport along `Fintype.equivFin F`, the claim reduces to `Type 0`. Assuming
failure for $(m, r, d)$, for each $k \in \mathbb{N}$ there is a finite field $F_k$ ($q_k = |F_k|$)
and a family $P_k$ of degree $\le d$ with $k + 1 < |Z_k|$ and $(k + 1) |Z_k| < q_k$. Using
`PaperLib.AlgebraicGeometry.LangWeilHypersurface.UltraproductZeroLocus`, passing to a
nonprincipal ultraproduct $K = \prod_{\mathcal{U}} F_k$ (`Filter.Product`) produces a perfect field
$K$ and an infinite zero locus $Z_\infty \subseteq K^m$, whose vanishing ideal has a minimal prime
$\mathfrak{p}$ with $Z_\infty \cap V_K(\mathfrak{p})$ infinite and equal vanishing ideal. The
birational hypersurface model produces an absolutely irreducible polynomial
$H \in K[T_0, \dots, T_{s-1}, Y]$ monic in $Y$ ($s \ge 1$) together with a Bézout-certified
rational inverse. Lifting along $\mathcal{U}$ via `UltraMvPoly.embedPoly` and combining
Cafure--Matera with Schwartz--Zippel gives $|Z_k| \ge q_k / 2$ $\mathcal{U}$-eventually, a
contradiction.

## Main declarations

* `MvPolynomial.affineCommonZeroFinset`, `MvPolynomial.affineCommonZeroCard`: finite rational common
  zero locus and point count of a family of multivariate polynomials over a finite semiring.
* `MvPolynomial.exists_card_affineCommonZero_le_or_ge_div`,
  `MvPolynomial.exists_affineCommonZeroCard_le_or_ge_div`,
  `MvPolynomial.exists_natCard_affineCommonZero_le_or_ge_div`: Bukh--Conlon affine dichotomy.
* `MvPolynomial.affineCommonZeroCard_point_witness`,
  `MvPolynomial.affineCommonZeroCard_hyperplane_witness`,
  `MvPolynomial.exists_affineCommonZero_bounded_and_linear_witness`: `[Nontrivial]` witnesses.
-/

@[expose] public section

open Filter

universe u

namespace MvPolynomial

/-! ### 1. Finite rational common zero loci and cardinalities -/

section CommonZeroAPI

variable (F : Type*) [CommSemiring F] [Fintype F]

/-- Finite rational common zero locus $\{x \in F^\sigma \mid \forall j,\, P_j(x) = 0\}$ of a
family `P : ι → MvPolynomial σ F`. -/
noncomputable def affineCommonZeroFinset [DecidableEq F] {σ ι : Type*} [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ F) : Finset (σ → F) :=
  let _ : DecidableEq σ := Classical.decEq σ
  Finset.univ.filter (fun x ↦ ∀ j, eval x (P j) = 0)

/-- Definitional formula for `MvPolynomial.affineCommonZeroFinset`. -/
theorem affineCommonZeroFinset_def [DecidableEq F] {σ ι : Type*} [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ F) :
    affineCommonZeroFinset F P =
      @Finset.filter (σ → F) (fun x ↦ ∀ j, eval x (P j) = 0) (Classical.decPred _)
        (@Finset.univ (σ → F) (by classical infer_instance)) := by
  classical ext x; simp [affineCommonZeroFinset]

@[simp, grind =]
theorem mem_affineCommonZeroFinset_iff [DecidableEq F] {σ ι : Type*} [Fintype σ] [Fintype ι]
    {P : ι → MvPolynomial σ F} {x : σ → F} :
    x ∈ affineCommonZeroFinset F P ↔ ∀ j, eval x (P j) = 0 := by
  classical simp [affineCommonZeroFinset]

/-- Cardinality of the rational common zero locus $\{x \in F^\sigma \mid \forall j,\, P_j(x) = 0\}$
of a family `P : ι → MvPolynomial σ F`. -/
noncomputable def affineCommonZeroCard {σ ι : Type*} [Fintype σ] (P : ι → MvPolynomial σ F) : ℕ :=
  by classical exact Fintype.card {x : σ → F // ∀ j, eval x (P j) = 0}

/-- Definitional formula for `MvPolynomial.affineCommonZeroCard`. -/
theorem affineCommonZeroCard_def {σ ι : Type*} [Fintype σ] (P : ι → MvPolynomial σ F) :
    affineCommonZeroCard F P =
      @Fintype.card {x : σ → F // ∀ j, eval x (P j) = 0} (by classical infer_instance) := by
  classical dsimp only [affineCommonZeroCard]

/-- `MvPolynomial.affineCommonZeroCard` equals `Nat.card` of the common-zero subtype. -/
theorem affineCommonZeroCard_eq_natCard {σ ι : Type*} [Fintype σ] (P : ι → MvPolynomial σ F) :
    affineCommonZeroCard F P = Nat.card {x : σ → F // ∀ j, eval x (P j) = 0} := by
  classical simp [affineCommonZeroCard, Nat.card_eq_fintype_card]

@[simp, grind =]
theorem card_affineCommonZeroFinset [DecidableEq F] {σ ι : Type*} [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ F) :
    (affineCommonZeroFinset F P).card = affineCommonZeroCard F P := by
  classical
  rw [affineCommonZeroCard_eq_natCard, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)

/-- `MvPolynomial.affineCommonZeroCard` equals the cardinality of
`MvPolynomial.affineCommonZeroFinset`. -/
theorem affineCommonZeroCard_eq_card_finset [DecidableEq F] {σ ι : Type*} [Fintype σ] [Fintype ι]
    (P : ι → MvPolynomial σ F) :
    affineCommonZeroCard F P = (affineCommonZeroFinset F P).card :=
  (card_affineCommonZeroFinset F P).symm

/-- Transporting a polynomial family across a ring isomorphism preserves the rational common zero
count. -/
theorem affineCommonZeroCard_map_ringEquiv {K : Type*} [CommSemiring K] [Fintype K]
    {σ ι : Type*} [Fintype σ] (e : F ≃+* K) (P : ι → MvPolynomial σ F) :
    affineCommonZeroCard K (fun j ↦ (P j).map e.toRingHom) = affineCommonZeroCard F P := by
  rw [affineCommonZeroCard_eq_natCard, affineCommonZeroCard_eq_natCard]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e.symm ∘ x.val, fun j ↦ e.injective ?_⟩
      invFun := fun x ↦ ⟨e ∘ x.val, fun j ↦ ?_⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ e.apply_symm_apply (x.val i))
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ e.symm_apply_apply (x.val i)) }
  · have hev : e (eval (e.symm ∘ x.val) (P j)) = eval x.val ((P j).map e.toRingHom) := by
      rw [eval_map, eval]
      simpa [Function.comp_def] using (hom_eval₂ (P j) (RingHom.id F) e.toRingHom (e.symm ∘ x.val))
    rw [hev, x.property j, map_zero]
  · have hev : eval (e ∘ x.val) ((P j).map e.toRingHom) = e (eval x.val (P j)) := by
      rw [eval_map, eval]
      simpa [Function.comp_def] using (hom_eval₂ (P j) (RingHom.id F) e.toRingHom x.val).symm
    rw [hev, x.property j, map_zero]

end CommonZeroAPI

/-! ### 2. Finite-field dichotomy via ultraproducts and Cafure--Matera -/

section MainDichotomy

/-- Fiberwise bound on `V(H) ∩ {W(T) = 0}` when `H` is monic in `Y` and `0 ≠ W ∈ F[T]`. -/
private lemma card_affineZero_monic_and_baseZero_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {s : ℕ} (H : MvPolynomial (Option (Fin s)) F) (W : MvPolynomial (Fin s) F)
    (hH_monic : (optionEquivLeft F (Fin s) H).Monic) (hW : W ≠ 0) :
    Fintype.card {v : Option (Fin s) → F // eval v H = 0 ∧ eval (v ∘ Option.some) W = 0} ≤
      (optionEquivLeft F (Fin s) H).natDegree * W.totalDegree * Fintype.card F ^ (s - 1) := by
  classical
  set e := (optionEquivLeft F (Fin s) H).natDegree
  let S : Finset (Option (Fin s) → F) :=
    Finset.univ.filter fun v ↦ eval v H = 0 ∧ eval (v ∘ Option.some) W = 0
  let B : Finset (Fin s → F) := Finset.univ.filter fun t ↦ eval t W = 0
  have hB_card : B.card ≤ W.totalDegree * Fintype.card F ^ (s - 1) := by
    simpa [B, Fintype.piFinset_univ, Fintype.card_fin, Nat.mul_comm] using
      card_filter_piFinset_eval_eq_zero_le hW Finset.univ
  have hS_sub : S ⊆ B.biUnion fun t ↦
      ((Polynomial.map (eval t) (optionEquivLeft F (Fin s) H)).roots.toFinset).image
        (fun y ↦ Option.elim' y t) := by
    intro v hv
    obtain ⟨hvH, hvW⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_biUnion.mpr
      ⟨v ∘ Option.some, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvW⟩,
        Finset.mem_image.mpr ⟨v none, ?_, by ext i; cases i <;> rfl⟩⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hH_monic.map (eval (v ∘ Option.some))).ne_zero,
      Polynomial.IsRoot.def]
    have hopt := optionEquivLeft_elim_eval (R := F) (S₁ := Fin s) (v ∘ Option.some) (v none) H
    have hv_eq : (fun x ↦ Option.elim x (v none) (v ∘ Option.some)) = v := by
      ext i; cases i <;> rfl
    rw [hv_eq, hvH] at hopt; exact hopt.symm
  have hS_le : S.card ≤ B.card * e := by
    refine (Finset.card_le_card hS_sub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ t ∈ B, (((Polynomial.map (eval t) (optionEquivLeft F (Fin s) H)).roots.toFinset).image
            (fun y ↦ Option.elim' y t)).card
      _ ≤ ∑ t ∈ B, e := Finset.sum_le_sum fun t _ ↦
          Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (hH_monic.natDegree_map (eval t)).le))
      _ = B.card * e := by simp
  rw [Fintype.card_subtype]
  calc S.card ≤ B.card * e := hS_le
    _ = e * B.card := Nat.mul_comm _ _
    _ ≤ e * (W.totalDegree * Fintype.card F ^ (s - 1)) := Nat.mul_le_mul_left _ hB_card
    _ = e * W.totalDegree * Fintype.card F ^ (s - 1) := (Nat.mul_assoc _ _ _).symm

/-- Finite-field birational counting lower bound: `|V(H_k)| ≤ |Z(P_k)| + e * deg(b_k R_k) q^(s-1)`.
-/
private lemma affineHypersurfaceCard_le_commonZero_add_bad {F : Type*} [Field F] [Fintype F]
    {m r s : ℕ} (P : Fin r → MvPolynomial (Fin m) F) (H : MvPolynomial (Option (Fin s)) F)
    (a : Fin m → MvPolynomial (Option (Fin s)) F) (b R : MvPolynomial (Fin s) F)
    (U V : MvPolynomial (Option (Fin s)) F) (c0 d : MvPolynomial (Fin m) F)
    (ct : Fin s → MvPolynomial (Fin m) F) (QP : Fin r → MvPolynomial (Option (Fin s)) F)
    (Qy : MvPolynomial (Option (Fin s)) F) (Qt : Fin s → MvPolynomial (Option (Fin s)) F)
    (hH_monic : (optionEquivLeft F (Fin s) H).Monic) (hb : b ≠ 0) (hR : R ≠ 0)
    (hbezout : U * H + V * rationalSubst d a (rename Option.some b) = rename Option.some R)
    (hQP : ∀ j, rationalSubst (P j) a (rename Option.some b) = QP j * H)
    (hQy : (rename Option.some b) ^ d.totalDegree * rationalSubst c0 a (rename Option.some b) -
      X none * (rename Option.some b) ^ c0.totalDegree *
        rationalSubst d a (rename Option.some b) = Qy * H)
    (hQt : ∀ l, (rename Option.some b) ^ d.totalDegree *
      rationalSubst (ct l) a (rename Option.some b) -
      X (some l) * (rename Option.some b) ^ (ct l).totalDegree *
        rationalSubst d a (rename Option.some b) = Qt l * H) :
    affineHypersurfaceCard F H ≤
      affineCommonZeroCard F P +
        (optionEquivLeft F (Fin s) H).natDegree * (b * R).totalDegree *
          Fintype.card F ^ (s - 1) := by
  classical
  let Good := {v : Option (Fin s) → F // eval v H = 0 ∧ eval (v ∘ Option.some) (b * R) ≠ 0}
  let Bad := {v : Option (Fin s) → F // eval v H = 0 ∧ eval (v ∘ Option.some) (b * R) = 0}
  let All := {v : Option (Fin s) → F // eval v H = 0}
  have hsplit : Fintype.card All = Fintype.card Good + Fintype.card Bad := by
    let e : All ≃ Good ⊕ Bad :=
      { toFun := fun v ↦
          if h : eval (v.val ∘ Option.some) (b * R) = 0 then Sum.inr ⟨v.val, v.property, h⟩
          else Sum.inl ⟨v.val, v.property, h⟩
        invFun := fun s ↦ Sum.elim (fun g ↦ ⟨g.val, g.property.1⟩)
            (fun b' ↦ ⟨b'.val, b'.property.1⟩) s
        left_inv := fun v ↦ by
          by_cases h : eval (v.val ∘ Option.some) (b * R) = 0
          · simp only [dite_eq_left h, Sum.elim_inr]; rfl
          · simp only [dite_eq_right h, Sum.elim_inl]; rfl
        right_inv := fun s ↦ by
          cases s with
          | inl g => dsimp only [Sum.elim_inl]; rw [dite_eq_right g.property.2]
          | inr b' => dsimp only [Sum.elim_inr]; rw [dite_eq_left b'.property.2] }
    rw [Fintype.card_congr e, Fintype.card_sum]
  let φ : Good → {x : Fin m → F // ∀ j, eval x (P j) = 0} := fun v ↦
    ⟨fun i ↦ eval v.val (a i) / eval (v.val ∘ Option.some) b, fun j ↦ by
      have hb_ne : eval v.val (rename Option.some b) ≠ 0 := by
        rw [eval_rename]; exact fun h0 ↦ v.property.2 (by simp [map_mul, h0])
      have h0 : eval v.val (rationalSubst (P j) a (rename Option.some b)) = 0 := by
        rw [hQP j, map_mul, v.property.1, mul_zero]
      rw [eval_rationalSubst (P j) a (rename Option.some b) v.val hb_ne] at h0
      simpa [eval_rename] using (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hb_ne)⟩
  have hcoord : ∀ (v : Good) (idx : Option (Fin s)) (c : MvPolynomial (Fin m) F)
      (Q : MvPolynomial (Option (Fin s)) F),
      (rename Option.some b) ^ d.totalDegree * rationalSubst c a (rename Option.some b) -
        X idx * (rename Option.some b) ^ c.totalDegree *
          rationalSubst d a (rename Option.some b) = Q * H →
      v.val idx = eval (fun i ↦ eval v.val (a i) / eval (v.val ∘ Option.some) b) c /
        eval (fun i ↦ eval v.val (a i) / eval (v.val ∘ Option.some) b) d := by
    intro v idx c Q hident
    have hb_ne : eval v.val (rename Option.some b) ≠ 0 := by
      rw [eval_rename]; exact fun h0 ↦ v.property.2 (by simp [map_mul, h0])
    have hR_ne : eval v.val (rename Option.some R) ≠ 0 := by
      rw [eval_rename]; exact fun h0 ↦ v.property.2 (by simp [map_mul, h0])
    have hD_ne : eval v.val (rationalSubst d a (rename Option.some b)) ≠ 0 := fun hD0 ↦ by
      have h := congrArg (eval v.val) hbezout
      simp only [map_add, map_mul, v.property.1, hD0, mul_zero, add_zero] at h; exact hR_ne h.symm
    rw [eval_rationalSubst d a (rename Option.some b) v.val hb_ne] at hD_ne
    have hdx_ne : eval (fun i ↦ eval v.val (a i) / eval (v.val ∘ Option.some) b) d ≠ 0 := by
      simpa [eval_rename] using right_ne_zero_of_mul hD_ne
    have hpow_ne : (eval v.val (rename Option.some b)) ^ (d.totalDegree + c.totalDegree) ≠ 0 :=
      pow_ne_zero _ hb_ne
    have h0 := congrArg (eval v.val) hident
    simp only [map_sub, map_mul, map_pow, eval_X, v.property.1, mul_zero, sub_eq_zero] at h0
    rw [eval_rationalSubst c a (rename Option.some b) v.val hb_ne,
      eval_rationalSubst d a (rename Option.some b) v.val hb_ne] at h0
    have h0' : (eval v.val (rename Option.some b)) ^ (d.totalDegree + c.totalDegree) *
        eval (fun i ↦ eval v.val (a i) / eval (v.val ∘ Option.some) b) c =
        (eval v.val (rename Option.some b)) ^ (d.totalDegree + c.totalDegree) *
        (v.val idx * eval (fun i ↦ eval v.val (a i) / eval (v.val ∘ Option.some) b) d) := by
      simp only [eval_rename] at h0 ⊢; rw [pow_add]
      calc _ = (eval (v.val ∘ Option.some) b) ^ d.totalDegree *
            ((eval (v.val ∘ Option.some) b) ^ c.totalDegree *
              eval (fun i ↦ eval v.val (a i) / eval (v.val ∘ Option.some) b) c) := by ring
        _ = v.val idx * (eval (v.val ∘ Option.some) b) ^ c.totalDegree *
            ((eval (v.val ∘ Option.some) b) ^ d.totalDegree *
              eval (fun i ↦ eval v.val (a i) / eval (v.val ∘ Option.some) b) d) := h0
        _ = _ := by ring
    exact (eq_div_iff hdx_ne).mpr (mul_left_cancel₀ hpow_ne h0').symm
  have hφ_inj : Function.Injective φ := fun v₁ v₂ hEq ↦ by
    have hfun : (fun i ↦ eval v₁.val (a i) / eval (v₁.val ∘ Option.some) b) =
        (fun i ↦ eval v₂.val (a i) / eval (v₂.val ∘ Option.some) b) :=
      funext fun i ↦ congrFun (congrArg Subtype.val hEq) i
    apply Subtype.ext; ext idx; cases idx with
    | none => rw [hcoord v₁ none c0 Qy hQy, hcoord v₂ none c0 Qy hQy, hfun]
    | some l => rw [hcoord v₁ (some l) (ct l) (Qt l) (hQt l),
        hcoord v₂ (some l) (ct l) (Qt l) (hQt l), hfun]
  have hGood : Fintype.card Good ≤ affineCommonZeroCard F P := by
    rw [affineCommonZeroCard_eq_natCard, Fintype.card_eq_nat_card]
    exact Nat.card_le_card_of_injective φ hφ_inj
  have hBad := card_affineZero_monic_and_baseZero_le H (b * R) hH_monic (mul_ne_zero hb hR)
  rw [affineHypersurfaceCard_eq_natCard, ← Fintype.card_eq_nat_card, hsplit]
  exact Nat.add_le_add hGood hBad

/-- If `k + 1 < |Z_k|` for all `k`, then the ultraproduct common zero locus is infinite. -/
private lemma infinite_commonZero_of_ultraproduct {m r d : ℕ} {u : Ultrafilter ℕ}
    (hu_ge : ∀ N : ℕ, ∀ᶠ k in (u : Filter ℕ), N ≤ k)
    {F : ℕ → Type} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (Pk : ∀ k, Fin r → MvPolynomial (Fin m) (F k))
    (hPdeg : ∀ k j, (Pk k j).totalDegree ≤ d)
    (hZgt : ∀ k, k + 1 < affineCommonZeroCard (F k) (Pk k)) :
    {x : Fin m → (u : Filter ℕ).Product F |
      ∀ j, eval x (UltraMvPoly.ofMvPoly (u := u) d fun k ↦ Pk k j) = 0}.Infinite := by
  intro hfin
  classical
  let K := (u : Filter ℕ).Product F
  let P : Fin r → MvPolynomial (Fin m) K := fun j ↦ UltraMvPoly.ofMvPoly (u := u) d fun k ↦ Pk k j
  let S : Finset (Fin m → K) := hfin.toFinset
  set N := S.card + 1
  have hpts : ∀ k, N ≤ k → ∃ f : Fin N → (Fin m → F k), Function.Injective f ∧
      ∀ t j, eval (f t) (Pk k j) = 0 := fun k hk ↦ by
    have hcard : N ≤ Fintype.card {x : Fin m → F k // ∀ j, eval x (Pk k j) = 0} := by
      have h1 := hZgt k
      rw [affineCommonZeroCard_eq_natCard, ← Fintype.card_eq_nat_card] at h1; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hcard :
      Fintype.card (Fin N) ≤ Fintype.card {x : Fin m → F k // ∀ j, eval x (Pk k j) = 0})
    exact ⟨fun t ↦ (e t).val, fun a b hab ↦ e.injective (Subtype.ext hab), fun t j ↦
        (e t).property j⟩
  let pts : (k : ℕ) → Fin N → (Fin m → F k) := fun k ↦
    if hk : N ≤ k then (hpts k hk).choose else fun _ _ ↦ 0
  let xK : Fin N → (Fin m → K) := fun t i ↦ ((fun k ↦ pts k t i : (k : ℕ) → F k) : K)
  have hxK_mem : ∀ t : Fin N, ∀ j, eval (xK t) (P j) = 0 := fun t j ↦ by
    have hcoeff : ∀ e, (P j).coeff e = (((fun k ↦ (Pk k j).coeff e : (k : ℕ) → F k) : K)) :=
      UltraMvPoly.coeff_ofMvPoly (fun k ↦ Pk k j) (fun k ↦ hPdeg k j)
    have hT_sub : ∀ {R : Type} [CommRing R] (f : MvPolynomial (Fin m) R),
        f.totalDegree ≤ d → f.support ⊆ boundedMonomials m d := fun f hf e he ↦
      mem_boundedMonomials_of_sum_le ((le_totalDegree he).trans hf)
    have hP_deg : (P j).totalDegree ≤ d := by
      rw [totalDegree, Finset.sup_le_iff]; intro e he; by_contra! hgt
      refine mem_support_iff.mp he ?_
      rw [hcoeff e, ← Filter.Product.coe_zero, Filter.Product.coe_eq]
      exact Eventually.of_forall fun k ↦ coeff_eq_zero_of_totalDegree_lt ((hPdeg k j).trans_lt hgt)
    have hev : eval (xK t) (P j) = (((fun k ↦ eval (pts k t) (Pk k j) : (k : ℕ) → F k) : K)) := by
      have hL : eval (xK t) (P j) =
          ∑ e ∈ boundedMonomials m d, (P j).coeff e * ∏ i : Fin m, xK t i ^ e i := by
        rw [eval_eq']; exact Finset.sum_subset (hT_sub (P j) hP_deg) fun e _ hnot ↦ by
          rw [notMem_support_iff.mp hnot, zero_mul]
      have hR : ∀ k, eval (pts k t) (Pk k j) =
          ∑ e ∈ boundedMonomials m d, (Pk k j).coeff e * ∏ i : Fin m, pts k t i ^ e i := fun k ↦ by
        rw [eval_eq']; exact Finset.sum_subset (hT_sub (Pk k j) (hPdeg k j)) fun e _ hnot ↦ by
          rw [notMem_support_iff.mp hnot, zero_mul]
      have hterms : ∀ e ∈ boundedMonomials m d,
          (P j).coeff e * ∏ i : Fin m, xK t i ^ e i =
          (((fun k ↦ (Pk k j).coeff e * ∏ i : Fin m, pts k t i ^ e i) : (k : ℕ) → F k) : K) := by
        intro e _; rw [hcoeff e]
        have h1 := (UltraMvPoly.coe_prod (u := u) (F := F) Finset.univ
          (fun i k ↦ pts k t i ^ e i)).symm
        have h2 : (∏ i : Fin m, xK t i ^ e i) =
            ∏ i : Fin m, (((fun k ↦ pts k t i ^ e i) : (k : ℕ) → F k) : K) :=
          Finset.prod_congr rfl fun _ _ ↦ rfl
        have hprod : (∏ i : Fin m, xK t i ^ e i) =
            (((fun k ↦ ∏ i : Fin m, pts k t i ^ e i) : (k : ℕ) → F k) : K) := by
          rw [h2, h1]; congr 1; ext k; simp [Finset.prod_apply]
        rw [hprod, ← Filter.Product.coe_mul]; rfl
      rw [hL, Finset.sum_congr rfl hterms, ← Filter.Product.coe_sum]
      congr 1; ext k; simp [hR k, Finset.sum_apply]
    rw [hev, ← Filter.Product.coe_zero, Filter.Product.coe_eq]
    filter_upwards [hu_ge N] with k hk
    simp only [pts, dite_eq_left hk]; exact (hpts k hk).choose_spec.2 t j
  have hxK_inj : Function.Injective xK := fun t₁ t₂ hEq ↦ by
    by_contra hne
    have hall := (Finset.eventually_all (Finset.univ : Finset (Fin m))).mpr fun i _ ↦
      Filter.Product.coe_eq.mp (congrFun hEq i)
    obtain ⟨k, hkN, hkEq⟩ := ((hu_ge N).and hall).exists
    have hfun : pts k t₁ = pts k t₂ := funext fun i ↦ hkEq i (Finset.mem_univ i)
    simp only [pts, dite_eq_left hkN] at hfun; exact hne ((hpts k hkN).choose_spec.1 hfun)
  have hle := Finset.card_le_card (s := Finset.univ.image xK) (t := S) fun x hx ↦ by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx; exact hfin.mem_toFinset.mpr (hxK_mem t)
  rw [Finset.card_image_of_injective _ hxK_inj, Finset.card_fin] at hle; omega

/-- Transfer `Monic` and `natDegree` in `Y` along `UltraMvPoly.exists_lift_mvPoly`. -/
private lemma eventually_optionEquivLeft_monic_and_natDegree {u : Ultrafilter ℕ} {F : ℕ → Type}
    [∀ k, CommRing (F k)] [∀ k, Nontrivial (F k)] {s : ℕ}
    {H : MvPolynomial (Option (Fin s)) ((u : Filter ℕ).Product F)}
    (hH_monic : (optionEquivLeft ((u : Filter ℕ).Product F) (Fin s) H).Monic)
    (Hk : (k : ℕ) → MvPolynomial (Option (Fin s)) (F k))
    (hH_c : ∀ e, H.coeff e =
      (((fun k ↦ (Hk k).coeff e : (k : ℕ) → F k) : (u : Filter ℕ).Product F)))
    (hH_s : ∀ k, (Hk k).support ⊆ H.support) :
    ∀ᶠ k in (u : Filter ℕ),
      (optionEquivLeft (F k) (Fin s) (Hk k)).Monic ∧
      (optionEquivLeft (F k) (Fin s) (Hk k)).natDegree =
        (optionEquivLeft ((u : Filter ℕ).Product F) (Fin s) H).natDegree := by
  set eDeg := (optionEquivLeft ((u : Filter ℕ).Product F) (Fin s) H).natDegree
  have hopt_coeff : ∀ {R' : Type} [CommRing R'] (f : MvPolynomial (Option (Fin s)) R')
      (j : ℕ) (m : Fin s →₀ ℕ),
      ((optionEquivLeft R' (Fin s) f).coeff j).coeff m = f.coeff (m.optionElim j) := by
    intro R' _ f j m
    have h := optionEquivLeft_coeff_some_coeff_none (R := R') (S₁ := Fin s) (m.optionElim j) f
    have h1 : (m.optionElim j) none = j := by simp
    have h2 : (m.optionElim j).some = m := by ext l; simp
    rwa [h1, h2] at h
  have h0_elim : (0 : Fin s →₀ ℕ).optionElim eDeg = Finsupp.single none eDeg := by
    ext i; cases i <;> simp
  have hlc1 : H.coeff (Finsupp.single none eDeg) = 1 := by
    have h : ((optionEquivLeft ((u : Filter ℕ).Product F) (Fin s) H).coeff eDeg).coeff 0 = 1 := by
      rw [show (optionEquivLeft _ (Fin s) H).coeff eDeg =
        (optionEquivLeft _ (Fin s) H).leadingCoeff from rfl, hH_monic.leadingCoeff, coeff_one]
      simp
    rwa [hopt_coeff, h0_elim] at h
  have hlc_ev : ∀ᶠ k in (u : Filter ℕ), (Hk k).coeff (Finsupp.single none eDeg) = 1 :=
    Filter.Product.coe_eq.mp ((hH_c _).symm.trans (hlc1.trans Filter.Product.coe_one.symm))
  filter_upwards [hlc_ev] with k hck
  have hdeg_le : ∀ j, eDeg < j → (optionEquivLeft (F k) (Fin s) (Hk k)).coeff j = 0 :=
    fun j hj ↦ by
      ext m; rw [hopt_coeff]; change (Hk k).coeff (m.optionElim j) = 0
      by_contra hne0
      have hmH : m.optionElim j ∈ H.support := hH_s k (mem_support_iff.mpr hne0)
      have hj_mem : j ∈ (optionEquivLeft ((u : Filter ℕ).Product F) (Fin s) H).support := by
        rw [Polynomial.mem_support_iff]; intro h0
        have hm0 : ((optionEquivLeft ((u : Filter ℕ).Product F) (Fin s) H).coeff j).coeff m = 0 :=
          by rw [h0]; rfl
        rw [hopt_coeff] at hm0; exact mem_support_iff.mp hmH hm0
      have := Polynomial.le_natDegree_of_mem_supp j hj_mem; omega
  have hcoeff_e : (optionEquivLeft (F k) (Fin s) (Hk k)).coeff eDeg = 1 := by
    ext m; rw [hopt_coeff]
    by_cases hm : m = 0
    · subst hm; rw [h0_elim, hck, coeff_one]; simp
    · have hnotH : m.optionElim eDeg ∉ H.support := fun hmem ↦ mem_support_iff.mp hmem <| by
        rw [← hopt_coeff, show (optionEquivLeft _ (Fin s) H).coeff eDeg =
          (optionEquivLeft _ (Fin s) H).leadingCoeff from rfl, hH_monic.leadingCoeff,
          coeff_one, ite_eq_right hm]
      rw [notMem_support_iff.mp fun h ↦ hnotH (hH_s k h), coeff_one, ite_eq_right hm]
  have hnd : (optionEquivLeft (F k) (Fin s) (Hk k)).natDegree = eDeg :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg_le)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_e]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hcoeff_e], hnd⟩

/-- `Type 0` finite-field bounded-degree affine algebraic set dichotomy. -/
private lemma exists_affineCommonZeroCard_le_or_ge_div_type0 (m r d : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] (P : Fin r → MvPolynomial (Fin m) F),
        (∀ j, (P j).totalDegree ≤ d) →
        affineCommonZeroCard F P ≤ C ∨ Fintype.card F ≤ C * affineCommonZeroCard F P := by
  by_contra! hfail
  have hstep : ∀ k : ℕ, ∃ (Fk : Type) (_ : Field Fk) (_ : Fintype Fk)
      (Pk : Fin r → MvPolynomial (Fin m) Fk),
      (∀ j, (Pk j).totalDegree ≤ d) ∧ k + 1 < affineCommonZeroCard Fk Pk ∧
      (k + 1) * affineCommonZeroCard Fk Pk < Fintype.card Fk := fun k ↦ by
    obtain ⟨Fk, _, _, Pk, hdeg, h1, h2⟩ := hfail (k + 1) (Nat.succ_pos k)
    exact ⟨Fk, inferInstance, inferInstance, Pk, hdeg, h1, h2⟩
  choose F hField hFintype Pk hPdeg hZgt hqgt using hstep
  let : ∀ k, Field (F k) := hField
  let : ∀ k, Fintype (F k) := hFintype
  let u : Ultrafilter ℕ := Ultrafilter.of cofinite
  have hu_ge : ∀ N : ℕ, ∀ᶠ k in (u : Filter ℕ), N ≤ k := fun N ↦
    Ultrafilter.of_le cofinite
      (Filter.mem_cofinite.mpr ((Set.finite_lt_nat N).subset fun k hk ↦ by simpa using hk))
  let K := (u : Filter ℕ).Product F
  have : PerfectField K := UltraMvPoly.perfectField_of_finite
  let P : Fin r → MvPolynomial (Fin m) K :=
    fun j ↦ UltraMvPoly.ofMvPoly (u := u) d (fun k ↦ Pk k j)
  obtain ⟨𝔭, h𝔭prime, hJle, hZ𝔭_inf, hvan_eq⟩ :=
    exists_prime_vanishingIdeal_infinite (infinite_commonZero_of_ultraproduct hu_ge Pk hPdeg hZgt)
  have hP_mem : ∀ j, P j ∈ 𝔭 := fun j ↦ hJle (mem_vanishingIdeal_iff.mpr fun x hx ↦ by
    simpa [aeval_def, eval_eq'] using hx j)
  obtain ⟨s, hs, H, a, b, R, U, V, c0, dP, ct, QP, Qy, Qt,
    hH_abs, hH_monic, _, hb_ne, hR_ne, hbezout, hQP, hQy, hQt⟩ :=
    exists_birational_hypersurface_model P hP_mem
      (isIntegrallyClosedIn_fractionRing_of_eq_vanishingIdeal hvan_eq)
      (hZ𝔭_inf.mono Set.inter_subset_right)
  obtain ⟨Hk, hH_c, hH_s, hH_d⟩ := UltraMvPoly.exists_lift_mvPoly H
  choose ak ha_c ha_s _ using fun i : Fin m ↦ UltraMvPoly.exists_lift_mvPoly (a i)
  obtain ⟨bk, hb_c, hb_s, hb_d⟩ := UltraMvPoly.exists_lift_mvPoly b
  obtain ⟨Rk, hR_c, hR_s, hR_d⟩ := UltraMvPoly.exists_lift_mvPoly R
  obtain ⟨Uk, hU_c, hU_s, _⟩ := UltraMvPoly.exists_lift_mvPoly U
  obtain ⟨Vk, hV_c, hV_s, _⟩ := UltraMvPoly.exists_lift_mvPoly V
  obtain ⟨c0k, hc0_c, hc0_s, _⟩ := UltraMvPoly.exists_lift_mvPoly c0
  obtain ⟨dk, hd_c, hd_s, _⟩ := UltraMvPoly.exists_lift_mvPoly dP
  choose ctk hct_c hct_s _ using fun l : Fin s ↦ UltraMvPoly.exists_lift_mvPoly (ct l)
  choose QPk hQP_c hQP_s _ using fun j : Fin r ↦ UltraMvPoly.exists_lift_mvPoly (QP j)
  obtain ⟨Qyk, hQy_c, hQy_s, _⟩ := UltraMvPoly.exists_lift_mvPoly Qy
  choose Qtk hQt_c hQt_s _ using fun l : Fin s ↦ UltraMvPoly.exists_lift_mvPoly (Qt l)
  let eOpt : Option (Fin s) ≃ Fin (s + 1) :=
    { toFun := Option.elim' (Fin.last s) Fin.castSucc
      invFun := Fin.lastCases none some
      left_inv := fun i ↦ by cases i <;> simp
      right_inv := fun i ↦ by refine Fin.lastCases ?_ ?_ i <;> simp }
  have hHk_abs : ∀ᶠ k in (u : Filter ℕ), (Hk k).IsAbsolutelyIrreducible := by
    let H' := rename eOpt H
    let Hk' : (k : ℕ) → MvPolynomial (Fin (s + 1)) (F k) := fun k ↦ rename eOpt (Hk k)
    have hH'_abs : H'.IsAbsolutelyIrreducible := by
      rw [isAbsolutelyIrreducible_iff] at hH_abs ⊢
      rw [show H'.map (algebraMap K (AlgebraicClosure K)) =
        rename eOpt (H.map (algebraMap K (AlgebraicClosure K))) by simp [H', map_rename]]
      exact (MulEquiv.irreducible_iff
        (renameEquiv (AlgebraicClosure K) eOpt).toMulEquiv).mpr hH_abs
    have hrt : ∀ e : Fin (s + 1) →₀ ℕ,
        e = Finsupp.mapDomain eOpt (Finsupp.mapDomain eOpt.symm e) := fun e ↦ by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    have hH'_c : ∀ e, H'.coeff e = (((fun k ↦ (Hk' k).coeff e : (k : ℕ) → F k) : K)) := fun e ↦ by
      rw [hrt e, coeff_rename_mapDomain _ eOpt.injective, hH_c]
      congr 1; ext k; rw [coeff_rename_mapDomain _ eOpt.injective]
    have hH'_s : ∀ k, (Hk' k).support ⊆ H'.support := fun k e he ↦ by
      rw [hrt e, mem_support_iff, coeff_rename_mapDomain _ eOpt.injective] at he ⊢
      exact mem_support_iff.mp (hH_s k (mem_support_iff.mpr he))
    filter_upwards [UltraMvPoly.eventually_isAbsolutelyIrreducible_of_lift hH'_abs Hk' hH'_c hH'_s]
      with k hk
    rw [isAbsolutelyIrreducible_iff] at hk ⊢
    rw [show (Hk' k).map (algebraMap (F k) (AlgebraicClosure (F k))) =
      rename eOpt ((Hk k).map (algebraMap (F k) (AlgebraicClosure (F k)))) by
      simp [Hk', map_rename]] at hk
    exact (MulEquiv.irreducible_iff
      (renameEquiv (AlgebraicClosure (F k)) eOpt).toMulEquiv).mp hk
  have hHk_monic := eventually_optionEquivLeft_monic_and_natDegree hH_monic Hk hH_c hH_s
  have hsupp_ev : ∀ {σ : Type} (f : MvPolynomial σ K) (fk : (k : ℕ) → MvPolynomial σ (F k)),
      (∀ e, f.coeff e = (((fun k ↦ (fk k).coeff e : (k : ℕ) → F k) : K))) →
      (∀ k, (fk k).support ⊆ f.support) →
      ∀ᶠ k in (u : Filter ℕ), (fk k).support = f.support := fun f fk hc hs' ↦ by
    classical
    have hall := (Finset.eventually_all f.support).mpr fun e he ↦
      (u.eventually_not (p := fun k ↦ (fk k).coeff e = 0)).mpr fun h0 ↦
        mem_support_iff.mp he ((hc e).trans (Filter.Product.coe_eq.mpr h0))
    exact hall.mono fun k hk ↦
      Finset.Subset.antisymm (hs' k) fun e he ↦ mem_support_iff.mpr (hk e he)
  have hP_supp_ev : ∀ j : Fin r, ∀ᶠ k in (u : Filter ℕ), (Pk k j).support = (P j).support :=
    fun j ↦ by
      classical
      have hc := UltraMvPoly.coeff_ofMvPoly (u := u) (fun k ↦ Pk k j) (fun k ↦ hPdeg k j)
      have h1 := (Finset.eventually_all (P j).support).mpr fun e he ↦
        (u.eventually_not (p := fun k ↦ (Pk k j).coeff e = 0)).mpr fun h0 ↦
          mem_support_iff.mp he ((hc e).trans (Filter.Product.coe_eq.mpr h0))
      have h2 := (Finset.eventually_all
          ((boundedMonomials m d).filter fun e ↦ e ∉ (P j).support)).mpr fun e he ↦
        Filter.Product.coe_eq.mp ((hc e).symm.trans
          ((notMem_support_iff.mp (Finset.mem_filter.mp he).2).trans Filter.Product.coe_zero.symm))
      filter_upwards [h1, h2] with k hk1 hk2
      refine Finset.Subset.antisymm (fun e he ↦ ?_) fun e he ↦ mem_support_iff.mpr (hk1 e he)
      by_contra hnot
      exact mem_support_iff.mp he (hk2 e (Finset.mem_filter.mpr
        ⟨mem_boundedMonomials_of_sum_le ((le_totalDegree he).trans (hPdeg k j)), hnot⟩))
  let ProdOpt := (u : Filter ℕ).Product (fun k ↦ MvPolynomial (Option (Fin s)) (F k))
  have hemH : UltraMvPoly.embedPoly (u := u) H = (Hk : ProdOpt) :=
    UltraMvPoly.embedPoly_eq_coe_of_lift hH_c hH_s
  have hema : ∀ i, UltraMvPoly.embedPoly (u := u) (a i) = (ak i : ProdOpt) :=
    fun i ↦ UltraMvPoly.embedPoly_eq_coe_of_lift (ha_c i) (ha_s i)
  have hemb : UltraMvPoly.embedPoly (u := u) (rename Option.some b) =
      (((fun k ↦ rename Option.some (bk k)) :
        (k : ℕ) → MvPolynomial (Option (Fin s)) (F k)) : ProdOpt) := by
    rw [UltraMvPoly.embedPoly_rename, UltraMvPoly.embedPoly_eq_coe_of_lift hb_c hb_s,
      UltraMvPoly.mapRingHom_coe]; rfl
  have hemR : UltraMvPoly.embedPoly (u := u) (rename Option.some R) =
      (((fun k ↦ rename Option.some (Rk k)) :
        (k : ℕ) → MvPolynomial (Option (Fin s)) (F k)) : ProdOpt) := by
    rw [UltraMvPoly.embedPoly_rename, UltraMvPoly.embedPoly_eq_coe_of_lift hR_c hR_s,
      UltraMvPoly.mapRingHom_coe]; rfl
  have hemU : UltraMvPoly.embedPoly (u := u) U = (Uk : ProdOpt) :=
    UltraMvPoly.embedPoly_eq_coe_of_lift hU_c hU_s
  have hemV : UltraMvPoly.embedPoly (u := u) V = (Vk : ProdOpt) :=
    UltraMvPoly.embedPoly_eq_coe_of_lift hV_c hV_s
  have hemQy : UltraMvPoly.embedPoly (u := u) Qy = (Qyk : ProdOpt) :=
    UltraMvPoly.embedPoly_eq_coe_of_lift hQy_c hQy_s
  have hd_supp := hsupp_ev dP dk hd_c hd_s
  have hc0_supp := hsupp_ev c0 c0k hc0_c hc0_s
  have hbk_ne : ∀ᶠ k in (u : Filter ℕ), bk k ≠ 0 :=
    (hsupp_ev b bk hb_c hb_s).mono fun k hk h0 ↦
      hb_ne (support_eq_empty.mp (by rw [← hk, h0, support_zero]))
  have hRk_ne : ∀ᶠ k in (u : Filter ℕ), Rk k ≠ 0 :=
    (hsupp_ev R Rk hR_c hR_s).mono fun k hk h0 ↦
      hR_ne (support_eq_empty.mp (by rw [← hk, h0, support_zero]))
  have hbez_ev : ∀ᶠ k in (u : Filter ℕ),
      Uk k * Hk k + Vk k * rationalSubst (dk k) (fun i ↦ ak i k) (rename Option.some (bk k)) =
        rename Option.some (Rk k) := by
    have h := congrArg (UltraMvPoly.embedPoly (u := u)) hbezout
    rw [map_add, map_mul, map_mul, hemU, hemH, hemV,
      embedPoly_rationalSubst hd_c hd_supp hema hemb, hemR,
      ← Filter.Product.coe_mul, ← Filter.Product.coe_mul, ← Filter.Product.coe_add,
      Filter.Product.coe_eq] at h
    exact h
  have hQP_ev : ∀ᶠ k in (u : Filter ℕ), ∀ j : Fin r,
      rationalSubst (Pk k j) (fun i ↦ ak i k) (rename Option.some (bk k)) = QPk j k * Hk k := by
    suffices ∀ j : Fin r, ∀ᶠ k in (u : Filter ℕ),
        rationalSubst (Pk k j) (fun i ↦ ak i k) (rename Option.some (bk k)) = QPk j k * Hk k from
      ((Finset.eventually_all Finset.univ).mpr fun j _ ↦ this j).mono fun k hk j ↦
        hk j (Finset.mem_univ j)
    intro j
    have h := congrArg (UltraMvPoly.embedPoly (u := u)) (hQP j)
    rw [embedPoly_rationalSubst (UltraMvPoly.coeff_ofMvPoly _ fun k ↦ hPdeg k j) (hP_supp_ev j)
      hema hemb, map_mul, UltraMvPoly.embedPoly_eq_coe_of_lift (hQP_c j) (hQP_s j), hemH,
      ← Filter.Product.coe_mul, Filter.Product.coe_eq] at h
    exact h
  have hcoord_ev : ∀ (idx : Option (Fin s)) (c : MvPolynomial (Fin m) K)
      (ck : (k : ℕ) → MvPolynomial (Fin m) (F k))
      (hc_c : ∀ e, c.coeff e = (((fun k ↦ (ck k).coeff e : (k : ℕ) → F k) : K)))
      (hc_s : ∀ᶠ k in (u : Filter ℕ), (ck k).support = c.support)
      (Q : MvPolynomial (Option (Fin s)) K)
      (Qk : (k : ℕ) → MvPolynomial (Option (Fin s)) (F k))
      (hemQ : UltraMvPoly.embedPoly (u := u) Q = (Qk : ProdOpt)),
      (rename Option.some b) ^ dP.totalDegree * rationalSubst c a (rename Option.some b) -
        X idx * (rename Option.some b) ^ c.totalDegree *
          rationalSubst dP a (rename Option.some b) = Q * H →
      ∀ᶠ k in (u : Filter ℕ),
        (rename Option.some (bk k)) ^ (dk k).totalDegree *
          rationalSubst (ck k) (fun i ↦ ak i k) (rename Option.some (bk k)) -
        X idx * (rename Option.some (bk k)) ^ (ck k).totalDegree *
          rationalSubst (dk k) (fun i ↦ ak i k) (rename Option.some (bk k)) = Qk k * Hk k := by
    intro idx c ck hc_c hc_s Q Qk hemQ hident
    have h := congrArg (UltraMvPoly.embedPoly (u := u)) hident
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, UltraMvPoly.embedPoly_X,
      hemb, embedPoly_rationalSubst hc_c hc_s hema hemb,
      embedPoly_rationalSubst hd_c hd_supp hema hemb, hemQ, hemH,
      ← Filter.Product.coe_pow, ← Filter.Product.coe_pow,
      ← Filter.Product.coe_mul, ← Filter.Product.coe_mul, ← Filter.Product.coe_mul,
      ← Filter.Product.coe_mul, ← Filter.Product.coe_sub, Filter.Product.coe_eq] at h
    filter_upwards [h, hd_supp, hc_s] with k hk hds hcs
    have hdk : (dk k).totalDegree = dP.totalDegree := by simp [totalDegree, hds]
    have hck : (ck k).totalDegree = c.totalDegree := by simp [totalDegree, hcs]
    simpa [hdk, hck] using hk
  have hQy_ev := hcoord_ev none c0 c0k hc0_c hc0_supp Qy Qyk hemQy hQy
  have hQt_ev : ∀ᶠ k in (u : Filter ℕ), ∀ l : Fin s,
      (rename Option.some (bk k)) ^ (dk k).totalDegree *
        rationalSubst (ctk l k) (fun i ↦ ak i k) (rename Option.some (bk k)) -
      X (some l) * (rename Option.some (bk k)) ^ (ctk l k).totalDegree *
        rationalSubst (dk k) (fun i ↦ ak i k) (rename Option.some (bk k)) = Qtk l k * Hk k :=
    ((Finset.eventually_all Finset.univ).mpr fun l _ ↦
      hcoord_ev (some l) (ct l) (ctk l) (hct_c l) (hsupp_ev (ct l) (ctk l) (hct_c l) (hct_s l))
        (Qt l) (Qtk l) (UltraMvPoly.embedPoly_eq_coe_of_lift (hQt_c l) (hQt_s l)) (hQt l)).mono
      fun k hk l ↦ hk l (Finset.mem_univ l)
  set δ := H.totalDegree
  set eDeg := (optionEquivLeft K (Fin s) H).natDegree
  set Ccm : ℝ := ((δ : ℝ) - 1) * ((δ : ℝ) - 2) + 5 * (δ : ℝ) ^ ((13 : ℝ) / 3)
  set Cbad : ℕ := eDeg * (b.totalDegree + R.totalDegree)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (|Ccm| + (Cbad : ℝ)) + 2)
  have hM_sq : ∀ᶠ k in (u : Filter ℕ), (M + 2) ^ 2 ≤ Fintype.card (F k) :=
    (hu_ge (M + 2)).mono fun k hk ↦ by have := hZgt k; have := hqgt k; nlinarith
  obtain ⟨k, hkab, ⟨hkmon, hkdeg⟩, hkb, hkR, hkbez, hkQP, hkQy, hkQt, hkq_big, hk2⟩ :=
    (hHk_abs.and (hHk_monic.and (hbk_ne.and (hRk_ne.and (hbez_ev.and (hQP_ev.and
      (hQy_ev.and (hQt_ev.and (hM_sq.and (hu_ge 2)))))))))).exists
  classical
  have hcount := affineHypersurfaceCard_le_commonZero_add_bad (Pk k) (Hk k) (fun i ↦ ak i k)
    (bk k) (Rk k) (Uk k) (Vk k) (c0k k) (dk k) (fun l ↦ ctk l k) (fun j ↦ QPk j k) (Qyk k)
    (fun l ↦ Qtk l k) hkmon hkb hkR hkbez hkQP hkQy hkQt
  have hcm := abs_affineHypersurfaceCard_sub_pow_le_mul_rpow (F := F k) (σ := Option (Fin s)) hkab
  rw [show Fintype.card (Option (Fin s)) = s + 1 by simp] at hcm
  set q : ℕ := Fintype.card (F k)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hδk : (Hk k).totalDegree ≤ δ := hH_d k
  have hCcm_le : (((Hk k).totalDegree : ℝ) - 1) * (((Hk k).totalDegree : ℝ) - 2) +
      5 * ((Hk k).totalDegree : ℝ) ^ ((13 : ℝ) / 3) ≤ |Ccm| := by
    have hδkR : ((Hk k).totalDegree : ℝ) ≤ (δ : ℝ) := Nat.cast_le.mpr hδk
    have hpos : 1 ≤ (Hk k).totalDegree := Nat.succ_le_of_lt hkab.totalDegree_pos
    have h1 : (((Hk k).totalDegree : ℝ) - 1) * (((Hk k).totalDegree : ℝ) - 2) ≤
        ((δ : ℝ) - 1) * ((δ : ℝ) - 2) := by
      rcases eq_or_lt_of_le hpos with h1' | hge2
      · rw [← h1']; norm_num
        rcases eq_or_lt_of_le (show 1 ≤ δ from h1' ▸ hδk) with hδ1' | hδ2
        · rw [← hδ1']; norm_num
        · have : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ2
          nlinarith
      · have : (2 : ℝ) ≤ ((Hk k).totalDegree : ℝ) := by exact_mod_cast hge2
        nlinarith
    have h2 : 5 * ((Hk k).totalDegree : ℝ) ^ ((13 : ℝ) / 3) ≤ 5 * (δ : ℝ) ^ ((13 : ℝ) / 3) := by
      gcongr
    exact (add_le_add h1 h2).trans (le_abs_self Ccm)
  have hsqrt_ge : (M + 2 : ℝ) ≤ Real.sqrt (q : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hkq_big)
  have hbad_le : (optionEquivLeft (F k) (Fin s) (Hk k)).natDegree * (bk k * Rk k).totalDegree ≤
      Cbad := by
    rw [hkdeg]
    exact Nat.mul_le_mul_left _ ((totalDegree_mul _ _).trans (Nat.add_le_add (hb_d k) (hR_d k)))
  have hpow_rpow : (q : ℝ) ^ (((s + 1 : ℕ) : ℝ) - 3 / 2) =
      (q : ℝ) ^ (s - 1) * Real.sqrt (q : ℝ) := by
    have hs1 : (((s + 1 : ℕ) : ℝ) - 3 / 2) = ((s - 1 : ℕ) : ℝ) + 1 / 2 := by
      rw [Nat.cast_sub hs]; push_cast; ring
    rw [hs1, Real.rpow_add hq_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hpow_s : (q : ℝ) ^ s = (q : ℝ) ^ (s - 1) * (q : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  have hcm_lo : (q : ℝ) ^ s - |Ccm| * ((q : ℝ) ^ (s - 1) * Real.sqrt (q : ℝ)) ≤
      (affineHypersurfaceCard (F k) (Hk k) : ℝ) := by
    have h1 := (abs_le.mp hcm).1; rw [show s + 1 - 1 = s from rfl, hpow_rpow] at h1
    linarith [mul_le_mul_of_nonneg_right hCcm_le
      (by positivity : 0 ≤ (q : ℝ) ^ (s - 1) * Real.sqrt (q : ℝ))]
  have hcountR : (affineHypersurfaceCard (F k) (Hk k) : ℝ) ≤
      (affineCommonZeroCard (F k) (Pk k) : ℝ) + (Cbad : ℝ) * (q : ℝ) ^ (s - 1) := by
    have h1 : (affineHypersurfaceCard (F k) (Hk k) : ℝ) ≤
        (affineCommonZeroCard (F k) (Pk k) : ℝ) +
          (((optionEquivLeft (F k) (Fin s) (Hk k)).natDegree *
            (bk k * Rk k).totalDegree : ℕ) : ℝ) * (q : ℝ) ^ (s - 1) := by exact_mod_cast hcount
    have h2 : (((optionEquivLeft (F k) (Fin s) (Hk k)).natDegree *
        (bk k * Rk k).totalDegree : ℕ) : ℝ) ≤ (Cbad : ℝ) := by exact_mod_cast hbad_le
    nlinarith [pow_nonneg (le_of_lt hq_pos) (s - 1)]
  have hZ_ge_half : (q : ℝ) / 2 ≤ (affineCommonZeroCard (F k) (Pk k) : ℝ) := by
    have hqs1_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (s - 1) := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by linarith
    have herr : (|Ccm| + (Cbad : ℝ)) * Real.sqrt (q : ℝ) ≤ (q : ℝ) / 2 := by
      have hhalf : |Ccm| + (Cbad : ℝ) ≤ Real.sqrt (q : ℝ) / 2 := by linarith
      calc (|Ccm| + (Cbad : ℝ)) * Real.sqrt (q : ℝ)
        _ ≤ (Real.sqrt (q : ℝ) / 2) * Real.sqrt (q : ℝ) :=
            mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg _)
        _ = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) / 2 := by ring
        _ = (q : ℝ) / 2 := by rw [Real.mul_self_sqrt (le_of_lt hq_pos)]
    have hbad_le_sqrt : (Cbad : ℝ) ≤ (Cbad : ℝ) * Real.sqrt (q : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Cbad]
    nlinarith [pow_nonneg (le_of_lt hq_pos) (s - 1), hpow_s]
  have hcontra : ((k + 1 : ℕ) : ℝ) * (affineCommonZeroCard (F k) (Pk k) : ℝ) < (q : ℝ) := by
    exact_mod_cast hqgt k
  have hk3 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk2
  nlinarith

private def FinCarrier (n : ℕ) : Type := Fin n

private instance instFintypeFinCarrier (n : ℕ) : Fintype (FinCarrier n) :=
  inferInstanceAs (Fintype (Fin n))

/-- **Uniform Finite-Field Bounded-Degree Affine Algebraic Set Dichotomy** (`affineCommonZeroCard`
form, Bukh--Conlon): for every ambient dimension $m$, number of equations $r$, and total degree
bound $d$, there exists $C \ge 1$ such that for every finite field $F$ (in any universe) and every
family $P : \mathrm{Fin}\, r \to F[X_0, \dots, X_{m-1}]$ with $\deg(P_j) \le d$, either
`|Z_F(P)| ≤ C` or `|F| ≤ C * |Z_F(P)|`. -/
theorem exists_affineCommonZeroCard_le_or_ge_div (m r d : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (F : Type u) [Field F] [Fintype F] (P : Fin r → MvPolynomial (Fin m) F),
        (∀ j, (P j).totalDegree ≤ d) →
        affineCommonZeroCard F P ≤ C ∨ Fintype.card F ≤ C * affineCommonZeroCard F P := by
  obtain ⟨C, hC1, hC⟩ := exists_affineCommonZeroCard_le_or_ge_div_type0 m r d
  refine ⟨C, hC1, fun F _ _ P hdeg ↦ ?_⟩
  let e : F ≃ FinCarrier (Fintype.card F) := Fintype.equivFin F
  let _ : Field (FinCarrier (Fintype.card F)) := e.symm.field
  let φ : F ≃+* FinCarrier (Fintype.card F) := e.symm.ringEquiv.symm
  let P' : Fin r → MvPolynomial (Fin m) (FinCarrier (Fintype.card F)) :=
    fun j ↦ (P j).map φ.toRingHom
  have hdeg' : ∀ j, (P' j).totalDegree ≤ d := fun j ↦
    (Finset.sup_le fun m₀ hm₀ ↦
      le_totalDegree (support_map_subset φ.toRingHom (P j) hm₀)).trans (hdeg j)
  have hcard_eq := (affineCommonZeroCard_map_ringEquiv F φ P).symm
  have hF_eq : Fintype.card F = Fintype.card (FinCarrier (Fintype.card F)) := Fintype.card_congr e
  have hres := hC (FinCarrier (Fintype.card F)) P' hdeg'
  rwa [← hcard_eq, ← hF_eq] at hres

/-- **Uniform Finite-Field Bounded-Degree Affine Algebraic Set Dichotomy** (`Fintype.card` form,
Bukh--Conlon). -/
theorem exists_card_affineCommonZero_le_or_ge_div (m r d : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] (P : Fin r → MvPolynomial (Fin m) F),
        (∀ j, (P j).totalDegree ≤ d) →
        Fintype.card {x : Fin m → F // ∀ j, eval x (P j) = 0} ≤ C ∨
          Fintype.card F ≤ C * Fintype.card {x : Fin m → F // ∀ j, eval x (P j) = 0} := by
  obtain ⟨C, hC1, hC⟩ := exists_affineCommonZeroCard_le_or_ge_div.{u} m r d
  refine ⟨C, hC1, fun F _ _ _ P hdeg ↦ ?_⟩
  have h := hC F P hdeg
  rwa [affineCommonZeroCard_eq_natCard, ← Fintype.card_eq_nat_card] at h

/-- **Uniform Finite-Field Bounded-Degree Affine Algebraic Set Dichotomy** (`Nat.card` form,
Bukh--Conlon). -/
theorem exists_natCard_affineCommonZero_le_or_ge_div (m r d : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (F : Type u) [Field F] [Fintype F] (P : Fin r → MvPolynomial (Fin m) F),
        (∀ j, (P j).totalDegree ≤ d) →
        Nat.card {x : Fin m → F // ∀ j, eval x (P j) = 0} ≤ C ∨
          Fintype.card F ≤ C * Nat.card {x : Fin m → F // ∀ j, eval x (P j) = 0} := by
  obtain ⟨C, hC1, hC⟩ := exists_affineCommonZeroCard_le_or_ge_div.{u} m r d
  refine ⟨C, hC1, fun F _ _ P hdeg ↦ ?_⟩
  simpa only [affineCommonZeroCard_eq_natCard] using hC F P hdeg

end MainDichotomy

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

section DichotomyWitnesses

/-- Bounded-cardinality ($O(1)$) regime witness: `X 0 = 0, X 1 = 0` in `F^2` has `1` zero. -/
theorem affineCommonZeroCard_point_witness (F : Type u) [Field F] [Fintype F] :
    affineCommonZeroCard F (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) F) = 1 := by
  let e : {x : Fin 2 → F // ∀ j : Fin 2, eval x (![X 0, X 1] j) = 0} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, fun j ↦ by fin_cases j <;> simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext; ext i; fin_cases i
        · simpa using (hx 0).symm
        · simpa using (hx 1).symm
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  rw [affineCommonZeroCard_eq_natCard, Nat.card_congr e, Nat.card_fin]

/-- Linear-growth ($\Omega(q)$) regime witness: `X 0 = 0` in `F^2` has `Fintype.card F` zeros. -/
theorem affineCommonZeroCard_hyperplane_witness (F : Type u) [Field F] [Fintype F] :
    affineCommonZeroCard F (![X 0] : Fin 1 → MvPolynomial (Fin 2) F) = Fintype.card F := by
  let e : {x : Fin 2 → F // ∀ j : Fin 1, eval x (![X 0] j) = 0} ≃ F :=
    { toFun := fun x ↦ x.val 1
      invFun := fun y ↦ ⟨![0, y], fun j ↦ by fin_cases j; simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext; ext i; fin_cases i
        · simpa using (hx 0).symm
        · rfl
      right_inv := fun _ ↦ rfl }
  rw [affineCommonZeroCard_eq_natCard, Nat.card_congr e, Nat.card_eq_fintype_card]

/-- Combined `[Nontrivial]` non-vacuity witness attaining both branches of the affine dichotomy. -/
theorem exists_affineCommonZero_bounded_and_linear_witness (F : Type u) [Field F] [Fintype F] :
    (∃ P : Fin 2 → MvPolynomial (Fin 2) F,
        (∀ j, (P j).totalDegree ≤ 1) ∧ affineCommonZeroCard F P = 1) ∧
      (∃ Q : Fin 1 → MvPolynomial (Fin 2) F,
        (∀ j, (Q j).totalDegree ≤ 1) ∧ affineCommonZeroCard F Q = Fintype.card F) :=
  ⟨⟨![X 0, X 1], fun j ↦ by fin_cases j <;> simp [totalDegree_X],
      affineCommonZeroCard_point_witness F⟩,
    ⟨![X 0], fun j ↦ by fin_cases j; simp [totalDegree_X],
      affineCommonZeroCard_hyperplane_witness F⟩⟩

end DichotomyWitnesses

end MvPolynomial
