module

public import PaperLib.Combinatorics.FiniteFieldIncidence.Kakeya.JetCodimension
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.DirectionalOrder
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Hasse-Derivative Line Restrictions, Degree Filtration, and Discrete Kakeya Bound

This module connects point-wise multivariate Hasse-derivative vanishing conditions on `Fin d → F`
to projective direction-jet vanishing via affine-line restrictions and degree filtration, completing
the algebraic core of the Ellenberg–Oberlin–Tao finite-field Kakeya maximal theorem:

1. **Affine-line Hasse-jet transfer** (`eval_hasseDeriv_homogeneousComponent_eq_zero_of_line`):
   if a polynomial `P` of total degree `≤ m` vanishes at each point `p + t • v` of an affine line
   to Hasse order `w (p + t • v)`, then its top homogeneous component `homogeneousComponent m P`
   satisfies `(hasseDeriv β (homogeneousComponent m P))(v) = 0` whenever
   `m + Nat.card F * β.degree < ∑ t, w (p + t • v)`.
2. **Projective chart dehomogenization** (`hasseDeriv_dehomogenize`):
   evaluating coordinate `Xᵢ = 1` (`TauCeti.dehomogenize i`) commutes with Hasse derivatives
   supported on the remaining `n` variables and embeds `homogeneousSubmodule (Fin (n + 1)) F m`
   injectively into `restrictTotalDegree (Fin n) F m` of equal `F`-dimension.
3. **Degree-filtration rank-nullity inequality** (`sumHasseJetCodim_chart_le_sum_choose`):
   filtering the kernel of the point-jet map on `restrictTotalDegree (Fin (n + 1)) F M` by total
   degree bounds `sumHasseJetCodim N Bᵢ` above by `∑ x, (w x + n).choose (n + 1)`.
4. **Integer-weight finite-field Kakeya maximal inequality** (`sum_pow_line_sum_nat_le`):
   combining `sumHasseJetCodim_chart_le_sum_choose` with `sum_pow_sub_le_sumHasseJetCodim` across
   all `d` standard projective charts yields
   `∑ ω, (∑ t : F, g (p ω + t • ω.rep)) ^ d ≤ d * 8 ^ d * |F| ^ (d - 1) * ∑ x, (g x) ^ d`.

## Main declarations

- `FiniteFieldIncidence.eval_hasseDeriv_homogeneousComponent_eq_zero_of_line`: affine-line
  root-multiplicity transfer to homogeneous Hasse derivatives.
- `FiniteFieldIncidence.hasseDeriv_dehomogenize`: commutation of `TauCeti.dehomogenize` with Hasse
  derivatives supported away from the dehomogenized coordinate.
- `FiniteFieldIncidence.sumHasseJetCodim_chart_le_sum_choose`: degree-filtration rank-nullity
  upper bound on `sumHasseJetCodim`.
- `FiniteFieldIncidence.sum_pow_line_sum_nat_le`: exact `ℕ`-valued `ℓ^d` Kakeya maximal bound over
  arbitrary finite fields.

## References

* Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue, *Horizontal Kakeya maximal operators
  in finite Heisenberg groups: Exact exponents and applications*, arXiv:2603.02111 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteFieldIncidence

open scoped LinearAlgebra.Projectivization

/-! ### 1. Affine-line restriction of multivariate Hasse derivatives -/

private lemma degree_add_finsupp {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  classical
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.degree_apply]
  change ((a + b).sum fun _ e ↦ e) = (a.sum fun _ e ↦ e) + (b.sum fun _ e ↦ e)
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma totalDegree_hasseDeriv_le_sub {F : Type*} [Field F] {d m : ℕ}
    {P : MvPolynomial (Fin d) F} (hP : P.totalDegree ≤ m) (β : Fin d →₀ ℕ) :
    (MvPolynomial.hasseDeriv β P).totalDegree ≤ m - β.degree := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun μ hμ ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.hasseDeriv_coeff] at hμ
  have hsupp : μ + β ∈ P.support :=
    MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hμ)
  have hle := (MvPolynomial.le_totalDegree hsupp).trans hP
  have hsum_μ : (μ.sum fun _ e ↦ e) = μ.degree := by
    rw [Finsupp.degree_apply]
    rfl
  have hsum_add : ((μ + β).sum fun _ e ↦ e) = μ.degree + β.degree := by
    rw [← degree_add_finsupp, Finsupp.degree_apply]
    rfl
  rw [hsum_μ]
  rw [hsum_add] at hle
  omega

private lemma homogeneousComponent_hasseDeriv {F : Type*} [Field F] {d m : ℕ}
    (P : MvPolynomial (Fin d) F) {β : Fin d →₀ ℕ} (hβ : β.degree ≤ m) :
    MvPolynomial.homogeneousComponent (m - β.degree) (MvPolynomial.hasseDeriv β P) =
      MvPolynomial.hasseDeriv β (MvPolynomial.homogeneousComponent m P) := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.hasseDeriv_coeff,
    MvPolynomial.hasseDeriv_coeff, MvPolynomial.coeff_homogeneousComponent]
  have hdeg := degree_add_finsupp μ β
  by_cases hμ : μ.degree = m - β.degree
  · have hμβ : (μ + β).degree = m := by omega
    rw [ite_eq_left_iff.2 (fun h ↦ absurd hμ h),
      ite_eq_left_iff.2 (fun h ↦ absurd hμβ h)]
  · have hμβ : (μ + β).degree ≠ m := by omega
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hμ),
      ite_eq_right_iff.2 (fun h ↦ absurd h hμβ), mul_zero]

/-- **Affine-line Hasse-jet transfer.** If `P : MvPolynomial (Fin d) F` has total degree `≤ m` and
vanishes at each point `p + t • v` (`t ∈ F`) to Hasse order `w (p + t • v)`, then for every
multi-index `β` with `m + Nat.card F * β.degree < ∑ t : F, w (p + t • v)`, the Hasse derivative
`hasseDeriv β (homogeneousComponent m P)` vanishes at the direction vector `v`. -/
theorem eval_hasseDeriv_homogeneousComponent_eq_zero_of_line
    {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    {P : MvPolynomial (Fin d) F} (hP : P.totalDegree ≤ m)
    (p v : Fin d → F) (w : (Fin d → F) → ℕ)
    (hvan : ∀ (t : F) (α : Fin d →₀ ℕ),
      α.degree < w (p + t • v) →
        MvPolynomial.eval (p + t • v) (MvPolynomial.hasseDeriv α P) = 0)
    {β : Fin d →₀ ℕ}
    (hβ : m + Nat.card F * β.degree < ∑ t : F, w (p + t • v)) :
    MvPolynomial.eval v
      (MvPolynomial.hasseDeriv β (MvPolynomial.homogeneousComponent m P)) = 0 := by
  by_cases hβm : β.degree ≤ m
  · let Q : MvPolynomial (Fin d) F := MvPolynomial.hasseDeriv β P
    have hQ_deg : Q.totalDegree ≤ m - β.degree := totalDegree_hasseDeriv_le_sub hP β
    let lineSubst : Fin d → Polynomial F :=
      fun s ↦ Polynomial.C (p s) + Polynomial.C (v s) * Polynomial.X
    let g : Polynomial F := MvPolynomial.aeval lineSubst Q
    have hg_eval₂ :
        g = MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id F)) lineSubst Q := by
      dsimp only [g]
      rw [RingHom.comp_id, MvPolynomial.aeval_def, Polynomial.algebraMap_eq,
        MvPolynomial.coe_eval₂Hom]
    have hg_deg : g.natDegree ≤ m - β.degree := by
      rw [hg_eval₂]
      exact (MvPolynomial.natDegree_eval₂_C_add_C_mul_X_le Q (RingHom.id F) p v).trans hQ_deg
    have hg_top :
        g.coeff (m - β.degree) =
          MvPolynomial.eval v
            (MvPolynomial.hasseDeriv β (MvPolynomial.homogeneousComponent m P)) := by
      rw [hg_eval₂,
        MvPolynomial.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le Q (RingHom.id F) p v hQ_deg,
        MvPolynomial.eval₂_id, homogeneousComponent_hasseDeriv P hβm]
    suffices hg0 : g = 0 by
      rw [← hg_top, hg0, Polynomial.coeff_zero]
    by_contra hg_ne
    have hmult : ∀ t : F, w (p + t • v) - β.degree ≤ g.rootMultiplicity t := by
      intro t
      rw [Polynomial.le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hg_ne]
      intro r hr
      rw [← Polynomial.taylor_coeff]
      have htaylor_g :
          Polynomial.taylor t g =
            MvPolynomial.aeval
              (fun s ↦ Polynomial.C ((p + t • v) s) + Polynomial.C (v s) * Polynomial.X) Q := by
        have hcomp : Polynomial.taylor t g =
            Polynomial.aeval (Polynomial.X + Polynomial.C t) g := by
          refine Polynomial.induction_on' g (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun k c ↦ ?_)
          · rw [map_add, map_add, hp₁, hp₂]
          · simp [Polynomial.taylor_monomial, Polynomial.algebraMap_eq]
        rw [hcomp, MvPolynomial.comp_aeval_apply]
        congr 2
        funext s
        simp only [lineSubst, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Polynomial.algebraMap_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [htaylor_g, MvPolynomial.coeff_aeval_C_add_C_mul_X]
      have hhom0 :
          MvPolynomial.homogeneousComponent r (MvPolynomial.taylor (p + t • v) Q) = 0 := by
        ext γ
        rw [MvPolynomial.coeff_homogeneousComponent]
        change (if γ.degree = r then (MvPolynomial.taylor (p + t • v) Q).coeff γ else 0) = 0
        by_cases hγr : γ.degree = r
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hγr h), MvPolynomial.coeff_taylor]
          change MvPolynomial.eval (p + t • v)
            ((MvPolynomial.hasseDeriv γ).comp (MvPolynomial.hasseDeriv β) P) = 0
          have hγβ : (γ + β).degree < w (p + t • v) := by
            rw [degree_add_finsupp, hγr]
            omega
          rw [MvPolynomial.hasseDeriv_comp, LinearMap.smul_apply, map_nsmul,
            hvan t (γ + β) hγβ, smul_zero]
        · exact ite_eq_right_iff.2 fun h ↦ absurd h hγr
      rw [hhom0, map_zero]
    have hsum_mult :
        ∑ t : F, (w (p + t • v) - β.degree) ≤ m := by
      calc ∑ t : F, (w (p + t • v) - β.degree)
          ≤ ∑ t : F, g.rootMultiplicity t := Finset.sum_le_sum fun t _ ↦ hmult t
        _ ≤ g.natDegree := Polynomial.sum_rootMultiplicity_le_natDegree g Finset.univ
        _ ≤ m - β.degree := hg_deg
        _ ≤ m := Nat.sub_le _ _
    have hsum_w :
        ∑ t : F, w (p + t • v) ≤ m + Nat.card F * β.degree := by
      calc ∑ t : F, w (p + t • v)
          ≤ ∑ t : F, ((w (p + t • v) - β.degree) + β.degree) :=
            Finset.sum_le_sum fun t _ ↦ by omega
        _ = (∑ t : F, (w (p + t • v) - β.degree)) + Fintype.card F * β.degree := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ m + Nat.card F * β.degree := by
            rw [Nat.card_eq_fintype_card]
            exact Nat.add_le_add_right hsum_mult _
    exact absurd (lt_of_lt_of_le hβ hsum_w) (lt_irrefl _)
  · have hzero : MvPolynomial.hasseDeriv β (MvPolynomial.homogeneousComponent m P) = 0 := by
      ext μ
      rw [MvPolynomial.hasseDeriv_coeff, MvPolynomial.coeff_homogeneousComponent]
      have hne : (μ + β).degree ≠ m := by
        rw [degree_add_finsupp]
        omega
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hne), mul_zero]
      rfl
    rw [hzero, map_zero]

/-! ### 2. Projective chart dehomogenization -/

/-- `TauCeti.dehomogenize i` intertwines Hasse derivatives `∂^{γ'}` in `Fin n` with Hasse
derivatives `∂^{γ'.mapDomain i.succAbove}` supported away from coordinate `i`. -/
theorem hasseDeriv_dehomogenize {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin (n + 1))
    (γ' : Fin n →₀ ℕ) (P : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial.hasseDeriv γ' (TauCeti.dehomogenize i P) =
      TauCeti.dehomogenize i (MvPolynomial.hasseDeriv (γ'.mapDomain i.succAbove) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    let γ := γ'.mapDomain i.succAbove
    have hγi : γ i = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨j, hj⟩
      exact Fin.succAbove_ne i j hj
    have hγj : ∀ j : Fin n, γ (i.succAbove j) = γ' j :=
      fun j ↦ Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective γ' j
    rw [TauCeti.dehomogenize_monomial, MvPolynomial.hasseDeriv_monomial,
      MvPolynomial.hasseDeriv_monomial, TauCeti.dehomogenize_monomial]
    have hexp :
        Finsupp.equivFunOnFinite.symm (⇑s ∘ i.succAbove) - γ' =
          Finsupp.equivFunOnFinite.symm (⇑(s - γ) ∘ i.succAbove) := by
      ext j
      simp [hγj j]
    have hbinom :
        (γ'.prod fun j k ↦
            (Finsupp.equivFunOnFinite.symm (⇑s ∘ i.succAbove) j).choose k) =
          γ.prod fun k c ↦ (s k).choose c := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ Nat.choose_zero_right _),
        Finsupp.prod_fintype _ _ (fun _ ↦ Nat.choose_zero_right _),
        Fin.prod_univ_succAbove _ i, hγi, Nat.choose_zero_right, one_mul]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [hγj j]
    rw [hexp, hbinom]
  | add p q hp hq =>
    simp [hp, hq]

private noncomputable def dehomogenizeLinear {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F m →ₗ[F]
      MvPolynomial.restrictTotalDegree (Fin n) F m where
  toFun H :=
    ⟨TauCeti.dehomogenize i H.val,
      (MvPolynomial.mem_restrictTotalDegree _ m _).2 <|
        (TauCeti.totalDegree_dehomogenize_le i H.val).trans
          ((MvPolynomial.mem_restrictTotalDegree _ m _).1
            (MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree _ _ le_rfl H.property))⟩
  map_add' H₁ H₂ := by
    ext1
    simp [Submodule.coe_add]
  map_smul' c H := by
    ext1
    simp [SetLike.val_smul]

private lemma dehomogenizeLinear_injective {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (m : ℕ) :
    Function.Injective (dehomogenizeLinear (F := F) i m) := fun H₁ H₂ h ↦
  Subtype.ext (TauCeti.dehomogenize_injOn i m H₁.property H₂.property (congrArg Subtype.val h))

/-! ### 3. Degree-filtration rank-nullity inequality -/

private lemma sum_range_choose_succ (n M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), (m + n).choose n = (M + (n + 1)).choose (n + 1) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : M + 1 + (n + 1) = (M + (n + 1)) + 1 := by omega
    have h2 : M + 1 + n = M + (n + 1) := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

private noncomputable def jetOrderFinset (d M : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range M).biUnion fun k ↦ (Finset.univ : Finset (Fin d)).finsuppAntidiag k

private lemma mem_jetOrderFinset_iff {d M : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ jetOrderFinset d M ↔ α.degree < M := by
  rw [jetOrderFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hα⟩
    rw [Finset.mem_finsuppAntidiag] at hα
    rw [Finsupp.degree_eq_sum, hα.1]
    exact Finset.mem_range.1 hk
  · intro hlt
    refine ⟨α.degree, Finset.mem_range.2 hlt, ?_⟩
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨by rw [Finsupp.degree_eq_sum], fun _ _ ↦ Finset.mem_univ _⟩

private lemma card_jetOrderFinset_succ (n M : ℕ) :
    (jetOrderFinset (n + 1) M).card = (M + n).choose (n + 1) := by
  rcases M with _ | r
  · simp [jetOrderFinset]
  · rw [jetOrderFinset, Finset.card_biUnion]
    · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ,
        Fintype.card_fin, Nat.sum_range_multichoose]
      have h : r + 1 + n = r + (n + 1) := by omega
      rw [h]
    · intro k _ l _ hkl
      refine Finset.disjoint_left.2 fun s hk hl ↦ hkl ?_
      rw [Finset.mem_finsuppAntidiag] at hk hl
      exact hk.1.symm.trans hl.1

private lemma moduleFinite_restrictTotalDegree' {F : Type*} [Field F] (d M : ℕ) :
    Module.Finite F (MvPolynomial.restrictTotalDegree (Fin d) F M) := by
  classical
  let S := jetOrderFinset d (M + 1)
  let emb : {s : Fin d →₀ ℕ // s.degree ≤ M} → S :=
    fun s ↦ ⟨s.val, mem_jetOrderFinset_iff.2 (Nat.lt_succ_of_le s.property)⟩
  have hemb : Function.Injective emb := fun s₁ s₂ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hfin : Finite {s : Fin d →₀ ℕ // s.degree ≤ M} := Finite.of_injective emb hemb
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin d) F M)

private lemma finrank_map_eq_of_inj {F M₁ M₂ : Type*} [Field F]
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {f : M₁ →ₗ[F] M₂} (hf : Function.Injective f) (U : Submodule F M₁) :
    Module.finrank F (U.map f) = Module.finrank F U := by
  have hinj : Function.Injective (f.domRestrict U) := hf.comp Subtype.val_injective
  have hrng : LinearMap.range (f.domRestrict U) = U.map f := by
    ext x
    simp
  rw [← hrng]
  exact (LinearEquiv.ofInjective (f.domRestrict U) hinj).finrank_eq.symm

/-- **Degree-filtration rank-nullity bound.** On any projective chart `i : Fin (n + 1)` with line
base points `p : (Fin n → F) → (Fin (n + 1) → F)`, point-jet weights `w : (Fin (n + 1) → F) → ℕ`,
and induced chart budget `Bᵢ y := ∑ t : F, w (p y + t • i.insertNth 1 y)`,
`sumHasseJetCodim N Bᵢ ≤ ∑ x, (w x + n).choose (n + 1)` for every `N : ℕ`. -/
theorem sumHasseJetCodim_chart_le_sum_choose {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (i : Fin (n + 1)) (N : ℕ) (w : (Fin (n + 1) → F) → ℕ)
    (p : (Fin n → F) → (Fin (n + 1) → F)) :
    sumHasseJetCodim N
        (fun y : Fin n → F ↦ ∑ t : F, w (p y + t • i.insertNth (α := fun _ ↦ F) 1 y)) ≤
      ∑ x : Fin (n + 1) → F, (w x + n).choose (n + 1) := by
  classical
  let Bᵢ : (Fin n → F) → ℕ :=
    fun y ↦ ∑ t : F, w (p y + t • i.insertNth (α := fun _ ↦ F) 1 y)
  rcases N with _ | M
  · simp [sumHasseJetCodim_def]
  have hfin_amb : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F M) :=
    moduleFinite_restrictTotalDegree' (n + 1) M
  let JetSpace := ∀ x : Fin (n + 1) → F, jetOrderFinset (n + 1) (w x) → F
  let Φ : MvPolynomial.restrictTotalDegree (Fin (n + 1)) F M →ₗ[F] JetSpace :=
    LinearMap.pi fun x ↦ LinearMap.pi fun α ↦
      (MvPolynomial.aeval x).toLinearMap ∘ₗ MvPolynomial.hasseDeriv α.val ∘ₗ
        (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F M).subtype
  have hdim_Jet : Module.finrank F JetSpace =
      ∑ x : Fin (n + 1) → F, (w x + n).choose (n + 1) := by
    simp [JetSpace, Module.finrank_pi_fintype, card_jetOrderFinset_succ]
  let K : ℕ → Submodule F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F M) := fun m ↦
    { carrier := {Q | Q ∈ LinearMap.ker Φ ∧ Q.val.totalDegree ≤ m}
      zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
      add_mem' := fun {Q₁ Q₂} h₁ h₂ ↦
        ⟨Submodule.add_mem _ h₁.1 h₂.1,
          (MvPolynomial.totalDegree_add Q₁.val Q₂.val).trans (max_le h₁.2 h₂.2)⟩
      smul_mem' := fun c {Q} hQ ↦
        ⟨Submodule.smul_mem _ c hQ.1, by
          rw [SetLike.val_smul, MvPolynomial.smul_eq_C_mul]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hQ.2)⟩ }
  have hKM : K M = LinearMap.ker Φ := by
    ext Q
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (MvPolynomial.mem_restrictTotalDegree _ M Q.val).1 Q.property⟩⟩
  let π : ∀ m : ℕ, K m →ₗ[F] MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F m := fun m ↦
    { toFun := fun Q ↦
        ⟨MvPolynomial.homogeneousComponent m Q.val.val,
          MvPolynomial.homogeneousComponent_isHomogeneous m Q.val.val⟩
      map_add' := fun Q₁ Q₂ ↦ by
        ext1
        simp [Submodule.coe_add]
      map_smul' := fun c Q ↦ by
        ext1
        simp [SetLike.val_smul] }
  have hrange_π : ∀ m : ℕ,
      Module.finrank F (LinearMap.range (π m)) ≤
        Module.finrank F (boundedHasseJetSubmodule m Bᵢ) := by
    intro m
    have hfin_n : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin n) F m) :=
      moduleFinite_restrictTotalDegree' n m
    let U := (LinearMap.range (π m)).map (dehomogenizeLinear (F := F) i m)
    have hU_sub : U ≤ boundedHasseJetSubmodule m Bᵢ := by
      rintro _ ⟨_, ⟨⟨Q, hQ_ker, hQ_deg⟩, rfl⟩, rfl⟩
      rw [mem_boundedHasseJetSubmodule_iff]
      intro y γ' hγ'
      change MvPolynomial.eval y
        (MvPolynomial.hasseDeriv γ'
          (TauCeti.dehomogenize i (MvPolynomial.homogeneousComponent m Q.val))) = 0
      rw [hasseDeriv_dehomogenize, TauCeti.eval_dehomogenize]
      apply eval_hasseDeriv_homogeneousComponent_eq_zero_of_line hQ_deg (p y)
        (i.insertNth (α := fun _ ↦ F) 1 y) w
      · intro t α hα
        have hker_pt :
            MvPolynomial.aeval (p y + t • i.insertNth (α := fun _ ↦ F) 1 y)
              (MvPolynomial.hasseDeriv α Q.val) = 0 :=
          congrFun (congrFun hQ_ker (p y + t • i.insertNth (α := fun _ ↦ F) 1 y))
            ⟨α, mem_jetOrderFinset_iff.2 hα⟩
        rwa [MvPolynomial.aeval_eq_eval] at hker_pt
      · have hdeg_map : (γ'.mapDomain i.succAbove).degree = γ'.degree :=
          Finsupp.degree_mapDomain i.succAbove γ'
        rwa [hdeg_map]
    calc Module.finrank F (LinearMap.range (π m))
        = Module.finrank F U :=
          (finrank_map_eq_of_inj (dehomogenizeLinear_injective i m) _).symm
      _ ≤ Module.finrank F (boundedHasseJetSubmodule m Bᵢ) := Submodule.finrank_mono hU_sub
  have hker_π0 : LinearMap.ker (π 0) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨Q, _, hQ0⟩ hker
    rw [Submodule.mem_bot]
    ext1
    ext1
    have hhom0 : MvPolynomial.homogeneousComponent 0 Q.val = 0 := congrArg Subtype.val hker
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.eq_zero_of_le_zero hQ0)
    have hcoeff0 : Q.val.coeff 0 = 0 := by
      have h1 := congrArg (fun R : MvPolynomial (Fin (n + 1)) F ↦ R.coeff 0) hhom0
      simpa [MvPolynomial.coeff_homogeneousComponent] using h1
    rw [hc, hcoeff0, map_zero]
    rfl
  have hker_π_succ : ∀ m : ℕ,
      Module.finrank F (LinearMap.ker (π (m + 1))) = Module.finrank F (K m) := by
    intro m
    have hmap_eq : (LinearMap.ker (π (m + 1))).map (K (m + 1)).subtype = K m := by
      ext Q
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨Q', hQ'_ker, hQ'_deg⟩, hhom, rfl⟩
        refine ⟨hQ'_ker, ?_⟩
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun μ hμ ↦ ?_
        have hle := (MvPolynomial.le_totalDegree hμ).trans hQ'_deg
        have hne_top : (μ.sum fun _ e ↦ e) ≠ m + 1 := by
          intro heq
          have hdeg_μ : μ.degree = m + 1 := by
            rw [Finsupp.degree_apply]
            exact heq
          have hhom_val : MvPolynomial.homogeneousComponent (m + 1) Q'.val = 0 :=
            congrArg Subtype.val hhom
          have hc0 : (MvPolynomial.homogeneousComponent (m + 1) Q'.val).coeff μ = 0 := by
            rw [hhom_val]
            rfl
          rw [MvPolynomial.coeff_homogeneousComponent,
            ite_eq_left_iff.2 (fun h ↦ absurd hdeg_μ h)] at hc0
          exact (MvPolynomial.mem_support_iff.1 hμ) hc0
        omega
      · rintro ⟨hQ_ker, hQ_deg⟩
        refine ⟨⟨Q, hQ_ker, hQ_deg.trans (Nat.le_succ m)⟩, ?_, rfl⟩
        ext1
        exact MvPolynomial.homogeneousComponent_eq_zero (m + 1) Q.val
          (Nat.lt_succ_of_le hQ_deg)
    rw [← hmap_eq]
    exact (finrank_map_eq_of_inj (Submodule.subtype_injective _) _).symm
  have hK_le : ∀ m : ℕ,
      Module.finrank F (K m) ≤
        ∑ r ∈ Finset.range (m + 1), Module.finrank F (boundedHasseJetSubmodule r Bᵢ) := by
    intro m
    induction m with
    | zero =>
      have hrn := (π 0).finrank_range_add_finrank_ker
      rw [hker_π0, finrank_bot, add_zero] at hrn
      simpa [hrn.symm] using hrange_π 0
    | succ m ih =>
      have hrn := (π (m + 1)).finrank_range_add_finrank_ker
      rw [hker_π_succ m] at hrn
      rw [Finset.sum_range_succ, ← hrn, add_comm]
      exact Nat.add_le_add ih (hrange_π (m + 1))
  have hker_Φ_le :
      Module.finrank F (LinearMap.ker Φ) ≤
        ∑ m ∈ Finset.range (M + 1), Module.finrank F (boundedHasseJetSubmodule m Bᵢ) := by
    rw [← hKM]
    exact hK_le M
  have hamb_eq :
      Module.finrank F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F M) =
        ∑ m ∈ Finset.range (M + 1),
          Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F m) := by
    rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, ← sum_range_choose_succ n M]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
  have hcodim_sum :
      sumHasseJetCodim (M + 1) Bᵢ +
          ∑ m ∈ Finset.range (M + 1), Module.finrank F (boundedHasseJetSubmodule m Bᵢ) =
        Module.finrank F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F M) := by
    rw [sumHasseJetCodim_def, hamb_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfin_m : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin n) F m) :=
      moduleFinite_restrictTotalDegree' n m
    have hle_m := Submodule.finrank_le (boundedHasseJetSubmodule m Bᵢ)
    rw [hasseJetCodim_def]
    omega
  have hrn_Φ := Φ.finrank_range_add_finrank_ker
  have hrange_Φ : Module.finrank F (LinearMap.range Φ) ≤ Module.finrank F JetSpace :=
    Submodule.finrank_le (LinearMap.range Φ)
  rw [hdim_Jet] at hrange_Φ
  change sumHasseJetCodim (M + 1) Bᵢ ≤ _
  omega

/-! ### 4. Integer-weight finite-field Kakeya maximal inequality -/

private lemma descFactorial_bound {k n : ℕ} (hk : n + 1 ≤ k) (m : ℕ) :
    (n + 1).factorial * (k * m + n).choose (n + 1) ≤
      (2 * k) ^ (n + 1) * m ^ (n + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
    have hk_le : n < k * m := by
      calc n < n + 1 := Nat.lt_succ_self n
        _ ≤ k := hk
        _ = k * 1 := (mul_one k).symm
        _ ≤ k * m := Nat.mul_le_mul_left k hm1
    have hsum_le : k * m + n ≤ 2 * k * m := by nlinarith
    calc (n + 1).factorial * (k * m + n).choose (n + 1)
        = (k * m + n).descFactorial (n + 1) :=
          (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ ≤ (k * m + n) ^ (n + 1) := Nat.descFactorial_le_pow _ _
      _ ≤ (2 * k * m) ^ (n + 1) := Nat.pow_le_pow_left hsum_le _
      _ = (2 * k) ^ (n + 1) * m ^ (n + 1) := mul_pow _ _ _

/-- **Integer-weight finite-field Kakeya maximal bound.** For every `d ≥ 1`, every finite field `F`,
every `g : (Fin d → F) → ℕ`, and every choice of base points
`p : Projectivization F (Fin d → F) → (Fin d → F)`,
`∑ ω, (∑ t : F, g (p ω + t • ω.rep)) ^ d ≤
  d * 8 ^ d * Fintype.card F ^ (d - 1) * ∑ x, (g x) ^ d`. -/
theorem sum_pow_line_sum_nat_le {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) [Fintype (Projectivization F (Fin d → F))]
    (g : (Fin d → F) → ℕ)
    (p : Projectivization F (Fin d → F) → (Fin d → F)) :
    ∑ ω : Projectivization F (Fin d → F),
        (∑ t : F, g (p ω + t • ω.rep)) ^ d ≤
      d * 8 ^ d * Fintype.card F ^ (d - 1) * ∑ x : Fin d → F, (g x) ^ d := by
  classical
  cases d with
  | zero => omega
  | succ n =>
    let q := Fintype.card F
    have hq_card : Nat.card F = q := Nat.card_eq_fintype_card
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    let k := 2 * (n + 2) * q
    have hk_pos : 0 < k := by positivity
    have hk_ge : n + 1 ≤ k := by
      dsimp [k]
      nlinarith
    let A : Projectivization F (Fin (n + 1) → F) → ℕ :=
      fun ω ↦ ∑ t : F, g (p ω + t • ω.rep)
    let w : (Fin (n + 1) → F) → ℕ := fun x ↦ k * g x
    let N : ℕ := k * (q * ∑ x : Fin (n + 1) → F, g x) + 1
    have hA_le : ∀ ω, A ω ≤ q * ∑ x : Fin (n + 1) → F, g x := by
      intro ω
      calc ∑ t : F, g (p ω + t • ω.rep)
          ≤ ∑ _t : F, ∑ x : Fin (n + 1) → F, g x :=
            Finset.sum_le_sum fun t _ ↦
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        _ = q * ∑ x : Fin (n + 1) → F, g x := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hv_ne : ∀ (i : Fin (n + 1)) (y : Fin n → F),
        i.insertNth (α := fun _ ↦ F) 1 y ≠ 0 := by
      intro i y h0
      have hi := congrFun h0 i
      simp at hi
    let chartDir : Fin (n + 1) → (Fin n → F) → Projectivization F (Fin (n + 1) → F) :=
      fun i y ↦ Projectivization.mk F (i.insertNth (α := fun _ ↦ F) 1 y) (hv_ne i y)
    have hB_eq : ∀ (i : Fin (n + 1)) (y : Fin n → F),
        (∑ t : F, w (p (chartDir i y) + t • i.insertNth (α := fun _ ↦ F) 1 y)) =
          k * A (chartDir i y) := by
      intro i y
      obtain ⟨u, hu⟩ :=
        Projectivization.exists_smul_eq_mk_rep F
          (i.insertNth (α := fun _ ↦ F) 1 y) (hv_ne i y)
      dsimp only [w, A, chartDir]
      rw [← Finset.mul_sum]
      congr 1
      let e : F ≃ F :=
        { toFun := fun t ↦ t * (u : F)
          invFun := fun t ↦ t * ((u⁻¹ : Fˣ) : F)
          left_inv := fun t ↦ by
            dsimp only
            rw [mul_assoc, Units.mul_inv, mul_one]
          right_inv := fun t ↦ by
            dsimp only
            rw [mul_assoc, Units.inv_mul, mul_one] }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hsmul :
          (e t) • i.insertNth (α := fun _ ↦ F) 1 y =
            t • (Projectivization.mk F
              (i.insertNth (α := fun _ ↦ F) 1 y) (hv_ne i y)).rep := by
        dsimp [e]
        rw [← hu, Units.smul_def, smul_smul]
      rw [hsmul]
    have hchart_bound : ∀ i : Fin (n + 1),
        ∑ y : Fin n → F, (k * A (chartDir i y) - n * q) ^ (n + 1) ≤
          2 ^ n * q ^ n * (2 * k) ^ (n + 1) * ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1) := by
      intro i
      let Bᵢ : (Fin n → F) → ℕ :=
        fun y ↦ ∑ t : F, w (p (chartDir i y) + t • i.insertNth (α := fun _ ↦ F) 1 y)
      have hBᵢ_N : ∀ y, Bᵢ y ≤ N := by
        intro y
        change (∑ t : F, w (p (chartDir i y) + t • i.insertNth (α := fun _ ↦ F) 1 y)) ≤ N
        rw [hB_eq i y]
        exact (Nat.mul_le_mul_left k (hA_le _)).trans (Nat.le_succ _)
      have hlow := sum_pow_sub_le_sumHasseJetCodim n hBᵢ_N
      have hhigh := sumHasseJetCodim_chart_le_sum_choose i N w (fun y ↦ p (chartDir i y))
      have hlhs :
          (∑ y : Fin n → F, (Bᵢ y - n * Nat.card F) ^ (n + 1)) =
            ∑ y : Fin n → F, (k * A (chartDir i y) - n * q) ^ (n + 1) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hq_card]
        change (∑ t : F, w (p (chartDir i y) + t • i.insertNth (α := fun _ ↦ F) 1 y) -
          n * q) ^ (n + 1) = _
        rw [hB_eq i y]
      rw [hlhs, hq_card] at hlow
      have hchoose_sum :
          (n + 1).factorial * ∑ x : Fin (n + 1) → F, (w x + n).choose (n + 1) ≤
            (2 * k) ^ (n + 1) * ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ ↦ descFactorial_bound hk_ge (g x)
      calc ∑ y : Fin n → F, (k * A (chartDir i y) - n * q) ^ (n + 1)
          ≤ 2 ^ n * (n + 1).factorial * q ^ n * sumHasseJetCodim N Bᵢ := hlow
        _ ≤ 2 ^ n * (n + 1).factorial * q ^ n *
              ∑ x : Fin (n + 1) → F, (w x + n).choose (n + 1) :=
            Nat.mul_le_mul_left _ hhigh
        _ = 2 ^ n * q ^ n *
              ((n + 1).factorial * ∑ x : Fin (n + 1) → F, (w x + n).choose (n + 1)) := by
            ring
        _ ≤ 2 ^ n * q ^ n *
              ((2 * k) ^ (n + 1) * ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1)) :=
            Nat.mul_le_mul_left _ hchoose_sum
        _ = 2 ^ n * q ^ n * (2 * k) ^ (n + 1) *
              ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1) := by
            ring
    have hex_chart : ∀ ω : Projectivization F (Fin (n + 1) → F),
        ∃ p_iy : Fin (n + 1) × (Fin n → F), chartDir p_iy.1 p_iy.2 = ω := by
      intro ω
      have hex_i : ∃ i : Fin (n + 1), ω.rep i ≠ 0 := by
        by_contra! hall
        exact ω.rep_ne_zero (funext hall)
      obtain ⟨i, hi⟩ := hex_i
      let y : Fin n → F := fun j ↦ (ω.rep i)⁻¹ * ω.rep (i.succAbove j)
      refine ⟨(i, y), ?_⟩
      have hvec : (ω.rep i)⁻¹ • ω.rep = i.insertNth (α := fun _ ↦ F) 1 y := by
        funext r
        refine Fin.succAboveCases i ?_ (fun j ↦ ?_) r
        · simp [inv_mul_cancel₀ hi]
        · simp [y]
      have hmk :
          Projectivization.mk F (i.insertNth (α := fun _ ↦ F) 1 y) (hv_ne i y) =
            Projectivization.mk F ω.rep ω.rep_ne_zero :=
        (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨(ω.rep i)⁻¹, hvec⟩
      dsimp [chartDir]
      rwa [Projectivization.mk_rep] at hmk
    let sec : Projectivization F (Fin (n + 1) → F) → Fin (n + 1) × (Fin n → F) :=
      fun ω ↦ (hex_chart ω).choose
    have hsec_eq : ∀ ω, chartDir (sec ω).1 (sec ω).2 = ω :=
      fun ω ↦ (hex_chart ω).choose_spec
    have hsec_inj : Function.Injective sec := fun ω₁ ω₂ h ↦ by
      rw [← hsec_eq ω₁, ← hsec_eq ω₂, h]
    have hcover :
        ∑ ω : Projectivization F (Fin (n + 1) → F), (k * A ω - n * q) ^ (n + 1) ≤
          ∑ i : Fin (n + 1), ∑ y : Fin n → F,
            (k * A (chartDir i y) - n * q) ^ (n + 1) := by
      calc ∑ ω : Projectivization F (Fin (n + 1) → F), (k * A ω - n * q) ^ (n + 1)
          = ∑ ω : Projectivization F (Fin (n + 1) → F),
              (k * A (chartDir (sec ω).1 (sec ω).2) - n * q) ^ (n + 1) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [hsec_eq ω]
        _ = ∑ z ∈ Finset.univ.image sec,
              (k * A (chartDir z.1 z.2) - n * q) ^ (n + 1) :=
            (Finset.sum_image
              (f := fun z : Fin (n + 1) × (Fin n → F) ↦
                (k * A (chartDir z.1 z.2) - n * q) ^ (n + 1))
              fun _ _ _ _ h ↦ hsec_inj h).symm
        _ ≤ ∑ z : Fin (n + 1) × (Fin n → F),
              (k * A (chartDir z.1 z.2) - n * q) ^ (n + 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = ∑ i : Fin (n + 1), ∑ y : Fin n → F,
              (k * A (chartDir i y) - n * q) ^ (n + 1) :=
            Fintype.sum_prod_type _
    have hsum_charts :
        ∑ ω : Projectivization F (Fin (n + 1) → F), (k * A ω - n * q) ^ (n + 1) ≤
          (n + 1) * (2 ^ n * q ^ n * (2 * k) ^ (n + 1) *
            ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1)) := by
      refine hcover.trans ?_
      calc ∑ i : Fin (n + 1), ∑ y : Fin n → F,
              (k * A (chartDir i y) - n * q) ^ (n + 1)
          ≤ ∑ _i : Fin (n + 1),
              2 ^ n * q ^ n * (2 * k) ^ (n + 1) *
                ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1) :=
            Finset.sum_le_sum fun i _ ↦ hchart_bound i
        _ = (n + 1) * (2 ^ n * q ^ n * (2 * k) ^ (n + 1) *
              ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hpt_A : ∀ ω : Projectivization F (Fin (n + 1) → F),
        k ^ (n + 1) * (A ω) ^ (n + 1) ≤ 2 ^ (n + 1) * (k * A ω - n * q) ^ (n + 1) := by
      intro ω
      have hlin : k * A ω ≤ 2 * (k * A ω - n * q) := by
        rcases eq_or_ne (A ω) 0 with h0 | hpos
        · simp [h0]
        · have h1 : 1 ≤ A ω := Nat.one_le_iff_ne_zero.2 hpos
          have hk_nq : 2 * (n * q) ≤ k := by
            dsimp [k]
            nlinarith
          have hk_le : k ≤ k * A ω := le_mul_of_one_le_right (Nat.zero_le _) h1
          omega
      calc k ^ (n + 1) * (A ω) ^ (n + 1)
          = (k * A ω) ^ (n + 1) := (mul_pow _ _ _).symm
        _ ≤ (2 * (k * A ω - n * q)) ^ (n + 1) := Nat.pow_le_pow_left hlin _
        _ = 2 ^ (n + 1) * (k * A ω - n * q) ^ (n + 1) := mul_pow _ _ _
    have hmul_k :
        (∑ ω : Projectivization F (Fin (n + 1) → F), (A ω) ^ (n + 1)) * k ^ (n + 1) ≤
          ((n + 1) * 8 ^ (n + 1) * q ^ n *
            ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1)) * k ^ (n + 1) := by
      have hpow2 : 2 ^ (n + 1) * 2 ^ n * 2 ^ (n + 1) ≤ 8 ^ (n + 1) := by
        have h8 : (8 : ℕ) ^ (n + 1) = 2 ^ (3 * (n + 1)) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        rw [h8, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (∑ ω : Projectivization F (Fin (n + 1) → F), (A ω) ^ (n + 1)) * k ^ (n + 1)
          = ∑ ω : Projectivization F (Fin (n + 1) → F), k ^ (n + 1) * (A ω) ^ (n + 1) := by
            rw [mul_comm, Finset.mul_sum]
        _ ≤ ∑ ω : Projectivization F (Fin (n + 1) → F),
              2 ^ (n + 1) * (k * A ω - n * q) ^ (n + 1) :=
            Finset.sum_le_sum fun ω _ ↦ hpt_A ω
        _ = 2 ^ (n + 1) * ∑ ω : Projectivization F (Fin (n + 1) → F),
              (k * A ω - n * q) ^ (n + 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 ^ (n + 1) * ((n + 1) * (2 ^ n * q ^ n * (2 * k) ^ (n + 1) *
              ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1))) :=
            Nat.mul_le_mul_left _ hsum_charts
        _ = (2 ^ (n + 1) * 2 ^ n * 2 ^ (n + 1)) *
              ((n + 1) * q ^ n * (∑ x : Fin (n + 1) → F, (g x) ^ (n + 1)) * k ^ (n + 1)) := by
            rw [mul_pow 2 k (n + 1)]
            ring
        _ ≤ 8 ^ (n + 1) *
              ((n + 1) * q ^ n * (∑ x : Fin (n + 1) → F, (g x) ^ (n + 1)) * k ^ (n + 1)) :=
            Nat.mul_le_mul_right _ hpow2
        _ = ((n + 1) * 8 ^ (n + 1) * q ^ n *
              ∑ x : Fin (n + 1) → F, (g x) ^ (n + 1)) * k ^ (n + 1) := by
            ring
    have hk_pow_pos : 0 < k ^ (n + 1) := pow_pos hk_pos _
    simpa [A, q] using Nat.le_of_mul_le_mul_right hmul_k hk_pow_pos

end FiniteFieldIncidence
