module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.StubOrder
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Survival Probabilities, Negative Correlation, PGF Approximation, and Tilted PMFs

Finite-sample survival analysis on the uniform stub-ordering space `StubOrder d m` for the
configuration model $\mathbb{CM}(\mathbf{d})$: exact falling-factorial survival probabilities,
power comparisons and negative correlation, weighted survival moments and Chebyshev concentration,
deterministic uniform finite-sample PGF curve approximation, and the exponentially tilted
subcritical degree distribution `tiltedPMF`.

## Main declarations

- `fallingProb_le_one`, `fallingProb_le_pow`, `pow_le_fallingProb`, `pow_sub_fallingProb_le`,
  `fallingProb_add_le_mul`, `ordProb_subset_rank_ge`.
- `weightedSurv`, `ordMean_weightedSurv`, `ordVar_weightedSurv_le`,
  `ordProb_weightedSurv_chebyshev`, `ordProb_unpertVertCount_chebyshev`,
  `ordProb_unpertStubCount_chebyshev`.
- `approx_unpertStubMean`, `approx_unpertVertMean`, `approx_unpertTotalVertMean`.
- `pgf_pos_of_pos_one`, `pgf_le_one`, `tiltedPMF`, `tiltedPMF_apply`, `tiltedPMF_apply_toReal`,
  `tiltedPMF_one_pos`, `tiltedPMF_summable_sq`, `tiltedPMF_summable_mean`, `tiltedPMF_mean`,
  `tiltedPMF_not_supercritical`.

## References

- S. Janson and M. J. Łuczak (2009), *A new approach to the giant component problem*,
  Random Structures & Algorithms **34**(2), 197–216, doi:10.1002/rsa.20231.
-/

public section

open Finset
open scoped ENNReal Topology
open ProbabilityTheory.ConfigurationModel

namespace PaperLib.ProbabilityTheory.ConfigurationModel

/-! ### 1. Exact Falling-Factorial Survival Probabilities and Negative Correlation -/

/-- The falling-factorial survival probability never exceeds `1`. -/
theorem fallingProb_le_one (N r k : ℕ) : fallingProb N r k ≤ 1 := by
  rw [fallingProb_def]; split_ifs with hk
  · refine prod_le_one₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have := mem_range.mp hi
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact Nat.cast_le.mpr (by omega)
  · exact zero_le_one

/-- Upper power bound $q_k(N, r) \le ((N - r) / N)^k$ for $0 < N$ and $r \le N$. -/
theorem fallingProb_le_pow {N r k : ℕ} (hN : 0 < N) (hr : r ≤ N) :
    fallingProb N r k ≤ ((N - r : ℝ) / (N : ℝ)) ^ k := by
  rw [fallingProb_def]; split_ifs with hk
  · rw [show ((N - r : ℝ) / (N : ℝ)) ^ k = ∏ _i ∈ range k, ((N - r : ℝ) / (N : ℝ)) by
      rw [prod_const, card_range]]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have := mem_range.mp hi
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hN),
      Nat.cast_sub (by omega), Nat.cast_sub hr, Nat.cast_sub (by omega)]
    nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) i]
  · exact pow_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hr)) (Nat.cast_nonneg _)) _

/-- Lower power bound $((N - r - k) / N)^k \le q_k(N, r)$ for $0 < N$ and $k \le N - r$. -/
theorem pow_le_fallingProb {N r k : ℕ} (hN : 0 < N) (hk : k ≤ N - r) :
    (((N - r - k : ℕ) : ℝ) / (N : ℝ)) ^ k ≤ fallingProb N r k := by
  rw [fallingProb_def]; simp only [hk, ↓reduceIte]
  rw [show (((N - r - k : ℕ) : ℝ) / (N : ℝ)) ^ k =
    ∏ _i ∈ range k, (((N - r - k : ℕ) : ℝ) / (N : ℝ)) by rw [prod_const, card_range]]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr (by omega))]
  exact mul_le_mul (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le N i))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem pow_sub_pow_le_mul {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    a ^ k - b ^ k ≤ (k : ℝ) * (a - b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := (mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba k)) ha1).trans ih
    have h2 := mul_le_of_le_one_right (sub_nonneg.mpr hba) (pow_le_one₀ (n :=
      k) hb0 (hba.trans ha1))
    push_cast; rw [pow_succ', pow_succ']; linarith

/-- Quantitative discrepancy bound $((N - r) / N)^k - q_k(N, r) \le k^2 / N$. -/
theorem pow_sub_fallingProb_le {N r k : ℕ} (hN : 0 < N) (hr : r ≤ N) :
    ((N - r : ℝ) / (N : ℝ)) ^ k - fallingProb N r k ≤ (k : ℝ) ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNr : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub hr
  have ha0 : 0 ≤ ((N - r : ℝ) / (N : ℝ)) :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hr)) hNpos.le
  have ha1 : ((N - r : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]; linarith [Nat.cast_nonneg (α := ℝ) r]
  by_cases hk : k ≤ N - r
  · have hba : ((N - r - k : ℕ) : ℝ) / (N : ℝ) ≤ (N - r : ℝ) / (N : ℝ) := by
      rw [← hNr]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hNpos.le
    have hdiff : (N - r : ℝ) / (N : ℝ) - ((N - r - k : ℕ) : ℝ) / (N : ℝ) = (k : ℝ) / (N : ℝ) := by
      rw [← hNr, ← sub_div, Nat.cast_sub hk]; ring
    exact (sub_le_sub_left (pow_le_fallingProb hN hk) _).trans
      ((pow_sub_pow_le_mul (by positivity) hba ha1 k).trans_eq (by rw [hdiff]; ring))
  · have hkpos : 1 ≤ k := by omega
    rw [fallingProb_def]; simp only [hk, ↓reduceIte, sub_zero]
    have hpow_le : ((N - r : ℝ) / (N : ℝ)) ^ k ≤ (N - r : ℝ) / (N : ℝ) := by
      simpa using pow_le_pow_of_le_one ha0 ha1 hkpos
    have hNr_le : (N - r : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (N - r : ℝ) ≤ (k : ℝ) := by rw [← hNr]; exact Nat.cast_le.mpr (by omega)
      nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hkpos]
    exact hpow_le.trans (div_le_div_of_nonneg_right hNr_le hNpos.le)

/-- Negative correlation for falling-factorial survival probabilities:
$q_{j + k}(N, r) \le q_j(N, r)\, q_k(N, r)$. -/
theorem fallingProb_add_le_mul (N r j k : ℕ) (hr : r ≤ N) :
    fallingProb N r (j + k) ≤ fallingProb N r j * fallingProb N r k := by
  rw [fallingProb_def]; split_ifs with hjk
  · rw [fallingProb_def, fallingProb_def]
    simp only [le_trans (Nat.le_add_right j k) hjk, le_trans (Nat.le_add_left k j) hjk, ↓reduceIte]
    rw [prod_range_add]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_)
      (prod_nonneg fun _ _ ↦ by positivity)
    have := mem_range.mp hi
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
      Nat.cast_sub (by omega), Nat.cast_sub hr, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub hr, Nat.cast_sub (by omega), Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) j]
  · exact mul_nonneg (fallingProb_nonneg _ _ _) (fallingProb_nonneg _ _ _)

private theorem descFactorial_mul_factorial_eq {N k : ℕ} (hk : k ≤ N) :
    N.descFactorial k * (N - k).factorial = N.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ]
    calc (N - k) * N.descFactorial k * (N - (k + 1)).factorial
        = N.descFactorial k * ((N - k) * (N - (k + 1)).factorial) := by ring
      _ = N.descFactorial k * (N - k).factorial := by
          congr 1; conv_rhs => rw [hsub, Nat.factorial_succ]; rw [← hsub]
      _ = N.factorial := ih (Nat.le_of_succ_le hk)

private theorem card_fin_ge (N r : ℕ) : Fintype.card {x : Fin N // r ≤ x.val} = N - r := by
  rw [Fintype.card_subtype]
  have hbij : #(univ.filter fun x : Fin N ↦ r ≤ x.val) = #(Ico r N) :=
    Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ mem_Ico.mpr ⟨(mem_filter.mp hx).2, x.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun b hb ↦ ⟨⟨b, (mem_Ico.mp hb).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hb).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

/-- Exact probability that every stub in `A` receives rank at least `r` in a uniform stub
ordering `ord : StubOrder d m`. -/
theorem ordProb_subset_rank_ge {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) (A : Finset (Stub d)) (r : ℕ) :
    ordProb (d := d) (m := m) (fun ord ↦ ∀ s ∈ A, r ≤ (ord.symm s).val) =
      fallingProb (2 * m) r #A := by
  classical
  rw [ordProb_def, card_stubOrder hm, fallingProb_def]
  have hcardStub : Fintype.card (Stub d) = 2 * m := by rw [card_stub, hm]
  split_ifs with hk
  · let E := {e : Stub d ≃ Fin (2 * m) // ∀ s ∈ A, r ≤ (e s).val}
    let Emb := {s : Stub d // s ∈ A} ↪ {x : Fin (2 * m) // r ≤ x.val}
    let Fib (f : Emb) :=
      {s : Stub d // s ∉ A} ≃ {x : Fin (2 * m) // ∀ a : {s : Stub d // s ∈ A}, (f a).val ≠ x}
    have hfilter_card :
        #(univ.filter fun ord : StubOrder d m ↦ ∀ s ∈ A, r ≤ (ord.symm s).val) =
          Fintype.card E := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr ⟨fun ⟨o, h⟩ ↦ ⟨o.symm, h⟩, fun ⟨e, h⟩ ↦ ⟨e.symm, by simpa using h⟩,
        fun ⟨o, _⟩ ↦ Subtype.ext o.symm_symm, fun ⟨e, _⟩ ↦ Subtype.ext e.symm_symm⟩
    let toSigma : E → Σ f : Emb, Fib f := fun ⟨e, he⟩ ↦
      ⟨⟨fun a ↦ ⟨e a.val, he a.val a.property⟩,
          fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))⟩,
        ⟨fun b ↦ ⟨e b.val, fun a h ↦ b.property (e.injective h ▸ a.property)⟩,
          fun y ↦ ⟨e.symm y.val, fun hm' ↦ y.property ⟨e.symm y.val, hm'⟩
              (e.apply_symm_apply y.val)⟩,
          fun b ↦ Subtype.ext (e.symm_apply_apply b.val),
          fun y ↦ Subtype.ext (e.apply_symm_apply y.val)⟩⟩
    let ofSigma : (Σ f : Emb, Fib f) → E := fun ⟨f, g⟩ ↦
      let toF : Stub d → Fin (2 * m) := fun s ↦
        if hs : s ∈ A then (f ⟨s, hs⟩).val else (g ⟨s, hs⟩).val
      have hinj : Function.Injective toF := fun s₁ s₂ h ↦ by
        dsimp [toF] at h
        by_cases h1 : s₁ ∈ A <;> by_cases h2 : s₂ ∈ A <;> simp only [h1, h2, ↓reduceDIte] at h
        · exact congrArg Subtype.val (f.injective (Subtype.ext h))
        · exact ((g ⟨s₂, h2⟩).property ⟨s₁, h1⟩ h).elim
        · exact ((g ⟨s₁, h1⟩).property ⟨s₂, h2⟩ h.symm).elim
        · exact congrArg Subtype.val (g.injective (Subtype.ext h))
      ⟨Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
          ⟨hinj, by rw [hcardStub, Fintype.card_fin]⟩),
        fun s hs ↦ by change r ≤
            (toF s).val; simp only [toF, hs, ↓reduceDIte]; exact (f ⟨s, hs⟩).property⟩
    have hE_equiv : E ≃ Σ f : Emb, Fib f :=
      ⟨toSigma, ofSigma,
        fun ⟨e, _⟩ ↦ Subtype.ext (Equiv.ext fun s ↦ by
          change (if hs : s ∈ A then e s else e s) = e s; split_ifs <;> rfl),
        fun ⟨f, g⟩ ↦ by
          have hfst : (toSigma (ofSigma ⟨f, g⟩)).1 = f := by
            ext a
            change (if hs : a.val ∈ A then (f ⟨a.val, hs⟩).val else (g ⟨a.val, hs⟩).val).val =
                (f a).val.val
            simp only [a.property, ↓reduceDIte, Subtype.coe_eta]
          have hsnd : ∀ (f₁ f₂ : Emb) (h : f₁ = f₂) (g₁ : Fib f₁) (g₂ : Fib f₂),
              (∀ b, (g₁ b).val = (g₂ b).val) → HEq g₁ g₂ := by
            rintro _ _ rfl _ _ h; exact heq_of_eq (Equiv.ext fun b ↦ Subtype.ext (h b))
          refine Sigma.ext hfst (hsnd _ _ hfst _ _ fun b ↦ ?_)
          change (if hs : b.val ∈ A then (f ⟨b.val, hs⟩).val else (g ⟨b.val, hs⟩).val) = (g b).val
          simp only [b.property, ↓reduceDIte, Subtype.coe_eta]⟩
    have hcard_fib : ∀ f : Emb, Fintype.card (Fib f) = (2 * m - #A).factorial := fun f ↦ by
      have hc1 : Fintype.card {s : Stub d // s ∉ A} = 2 * m - #A := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hcardStub]
      have hc2 : Fintype.card {x : Fin (2 * m) // ∀ a : {s : Stub d // s ∈ A}, (f a).val ≠ x} =
          2 * m - #A := by
        let img : Finset (Fin (2 * m)) := univ.image (fun a : {s : Stub d // s ∈ A} ↦ (f a).val)
        have heq_sub : {x : Fin (2 * m) // ∀ a : {s : Stub d // s ∈ A}, (f a).val ≠ x} ≃
            {x : Fin (2 * m) // x ∉ img} := Equiv.subtypeEquivRight fun x ↦ by
          simp only [img, mem_image, mem_univ, true_and, not_exists, ne_eq]
        rw [Fintype.card_congr heq_sub, Fintype.card_subtype_compl, Fintype.card_coe,
          Fintype.card_fin, card_image_of_injective _ fun _ _ h ↦ f.injective (Subtype.ext h),
          card_univ, Fintype.card_coe]
      rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hc1)
        (Fintype.equivFinOfCardEq hc2)), Fintype.card_perm, Fintype.card_fin]
    have hcard_E : Fintype.card E = (2 * m - r).descFactorial #A * (2 * m - #A).factorial := by
      rw [Fintype.card_congr hE_equiv, Fintype.card_sigma]
      simp_rw [hcard_fib, sum_const, card_univ, smul_eq_mul]
      rw [Fintype.card_embedding_eq, card_fin_ge, Fintype.card_coe]
    have hfac : ((2 * m).factorial : ℝ) =
        ((2 * m).descFactorial #A : ℝ) * ((2 * m - #A).factorial : ℝ) := by
      exact_mod_cast (descFactorial_mul_factorial_eq (hk.trans (Nat.sub_le (2 * m) r))).symm
    rw [hfilter_card, hcard_E, Nat.cast_mul, hfac,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  · have hemp : (univ.filter fun ord : StubOrder d m ↦ ∀ s ∈ A, r ≤ (ord.symm s).val) = ∅ := by
      rw [filter_eq_empty_iff]; intro ord _ hall
      have hle := Fintype.card_le_of_injective
        (fun a : {s : Stub d // s ∈ A} ↦ (⟨ord.symm a.val, hall a.val a.property⟩ : {x : Fin
            (2 * m) // r ≤
          x.val}))
        fun _ _ h ↦ Subtype.ext (ord.symm.injective (congrArg Subtype.val h))
      rw [Fintype.card_coe, card_fin_ge] at hle; exact hk hle
    simp [hemp]

/-! ### 2. Weighted Survival Moments, Negative-Correlation Variance, and Chebyshev Bounds -/

private def vertStubs {V : Type*} [DecidableEq V] (d : V → ℕ) (v : V) : Finset (Stub d) :=
  univ.image fun i : Fin (d v) ↦ (⟨v, i⟩ : Stub d)

private theorem card_vertStubs {V : Type*} [DecidableEq V] (d : V → ℕ) (v : V) :
    #(vertStubs d v) = d v := by
  rw [vertStubs, card_image_of_injective _ fun _ _ h ↦ by simpa using h, card_univ,
    Fintype.card_fin]

private theorem forall_vertStubs_iff {V : Type*} [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) (v : V) (r : ℕ) :
    (∀ s ∈ vertStubs d v, r ≤ (ord.symm s).val) ↔ (∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val) := by
  simp [vertStubs]

private theorem disjoint_vertStubs {V : Type*} [DecidableEq V] (d : V → ℕ) {u v : V}
    (huv : u ≠ v) : Disjoint (vertStubs d u) (vertStubs d v) := by
  rw [disjoint_left]; intro s hsu hsv
  simp only [vertStubs, mem_image, mem_univ, true_and] at hsu hsv
  obtain ⟨_, rfl⟩ := hsu; obtain ⟨_, hj⟩ := hsv; exact huv (congrArg Sigma.fst hj).symm

section WeightedSurvival

variable {V : Type*} [Fintype V]

/-- Weighted count of vertices all of whose stubs receive rank at least `r` under `ord`. -/
def weightedSurv {d : V → ℕ} {m : ℕ} (w : V → ℝ) (r : ℕ) (ord : StubOrder d m) : ℝ :=
  ∑ v : V, if ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val then w v else 0

theorem weightedSurv_def {d : V → ℕ} {m : ℕ} (w : V → ℝ) (r : ℕ) (ord : StubOrder d m) :
    weightedSurv w r ord =
      ∑ v : V, if ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val then w v else 0 := by rfl

private theorem ordProb_vert_surv [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) (v : V) (r : ℕ) :
    ordProb (d := d) (m := m) (fun ord ↦ ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val) =
      fallingProb (2 * m) r (d v) := by
  have hp : ordProb (d := d) (m := m) (fun ord ↦ ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val) =
      ordProb (d := d) (m := m) (fun ord ↦ ∀ s ∈ vertStubs d v, r ≤ (ord.symm s).val) :=
    le_antisymm (ordProb_mono fun ord h ↦ (forall_vertStubs_iff ord v r).mpr h)
      (ordProb_mono fun ord h ↦ (forall_vertStubs_iff ord v r).mp h)
  rw [hp, ordProb_subset_rank_ge hm, card_vertStubs]

/-- Exact expectation of `weightedSurv w r` under uniform stub orderings. -/
theorem ordMean_weightedSurv [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) (w : V → ℝ) (r : ℕ) :
    ordMean (d := d) (m := m) (weightedSurv w r) =
      ∑ v : V, w v * fallingProb (2 * m) r (d v) := by
  have hrew : weightedSurv (d := d) (m := m) w r = fun ord ↦ ∑ v : V,
      w v * (if ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val then (1 : ℝ) else 0) := by
    ext ord; rw [weightedSurv_def]; refine sum_congr rfl fun v _ ↦ ?_; split_ifs <;> ring
  rw [hrew, ordMean_sum]
  exact sum_congr rfl fun v _ ↦ by
    rw [ordMean_const_mul, ← ordProb_eq_ordMean_indicator, ordProb_vert_surv hm]

private theorem fallingProb_add_le_mul_any (N r j k : ℕ) :
    fallingProb N r (j + k) ≤ fallingProb N r j * fallingProb N r k := by
  rcases le_or_gt r N with hr | hr
  · exact fallingProb_add_le_mul N r j k hr
  · by_cases hjk : j + k = 0
    · simp [show j = 0 by omega, show k = 0 by omega]
    · rw [fallingProb_def]; simp only [show ¬ j + k ≤ N - r by omega, ↓reduceIte]
      exact mul_nonneg (fallingProb_nonneg _ _ _) (fallingProb_nonneg _ _ _)

/-- Negative-correlation variance bound $\mathrm{Var}(W_r) \le \sum_{v \in V} w(v)^2$ for
nonnegative vertex weights `w`. -/
theorem ordVar_weightedSurv_le [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (r : ℕ) :
    ordVar (d := d) (m := m) (weightedSurv w r) ≤ ∑ v : V, (w v) ^ 2 := by
  let I : V → StubOrder d m → ℝ :=
    fun v ord ↦ if ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val then (1 : ℝ) else 0
  let p : V → ℝ := fun v ↦ fallingProb (2 * m) r (d v)
  have hW_eq : weightedSurv (d := d) (m := m) w r = fun ord ↦ ∑ v : V, w v * I v ord := by
    ext ord; rw [weightedSurv_def]; refine sum_congr rfl fun v _ ↦ ?_; dsimp [I]; split_ifs <;> ring
  rw [ordVar_eq_ordMean_sq_sub_sq hm, ordMean_weightedSurv hm, hW_eq]
  have hsq1 : (fun ord : StubOrder d m ↦ (∑ v : V, w v * I v ord) ^ 2) =
      fun ord ↦ ∑ u : V, ∑ v : V, (w u * w v) * (I u ord * I v ord) := by
    ext ord; rw [sq, sum_mul_sum]; refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hsq2 : (∑ v : V, w v * p v) ^ 2 = ∑ u : V, ∑ v : V, (w u * w v) * (p u * p v) := by
    rw [sq, sum_mul_sum]; refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hsq1, hsq2, ordMean_sum]
  simp_rw [ordMean_sum, ordMean_const_mul, ← sum_sub_distrib, ← mul_sub]
  have hterm : ∀ u v : V, w u * w v * (ordMean (fun ord ↦ I u ord * I v ord) - p u * p v) ≤
      if u = v then (w u) ^ 2 else 0 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv
      have hII : (fun ord : StubOrder d m ↦ I u ord * I u ord) = I u := by
        ext ord; dsimp [I]; split_ifs <;> ring
      simp only [↓reduceIte, hII, I, ← ordProb_eq_ordMean_indicator, ordProb_vert_surv hm]
      have hbound : p u - p u * p u ≤ 1 := by
        nlinarith [fallingProb_le_one (2 * m) r (d u), fallingProb_nonneg (2 * m) r (d u)]
      nlinarith [mul_le_mul_of_nonneg_left hbound (mul_self_nonneg (w u))]
    · simp only [huv, ↓reduceIte]
      have hIuv : (fun ord : StubOrder d m ↦ I u ord * I v ord) =
          fun ord ↦ if ∀ s ∈ vertStubs d u ∪ vertStubs d v, r ≤ (ord.symm s).val then (1 : ℝ)
            else 0 := by
        ext ord; dsimp [I]
        have hiff : (∀ s ∈ vertStubs d u ∪ vertStubs d v, r ≤ (ord.symm s).val) ↔
            ((∀ i : Fin (d u), r ≤ (ord.symm ⟨u, i⟩).val) ∧
              (∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val)) := by
          simp only [mem_union, or_imp, forall_and, forall_vertStubs_iff]
        split_ifs with h1 h2 h3 h4 h5 <;> simp_all
      rw [hIuv, ← ordProb_eq_ordMean_indicator, ordProb_subset_rank_ge hm,
        card_union_of_disjoint (disjoint_vertStubs d huv), card_vertStubs, card_vertStubs]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw u) (hw v))
        (sub_nonpos.mpr (fallingProb_add_le_mul_any (2 * m) r (d u) (d v)))
  exact (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ hterm u v).trans_eq (by simp)

/-- Chebyshev concentration inequality for weighted survival counts `weightedSurv w r`. -/
theorem ordProb_weightedSurv_chebyshev [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (r : ℕ) {ε : ℝ}
    (hε : 0 < ε)
    [DecidablePred (fun ord : StubOrder d m ↦
      ε ≤ |weightedSurv w r ord - ∑ v : V, w v * fallingProb (2 * m) r (d v)|)] :
    ordProb (d := d) (m := m) (fun ord ↦
        ε ≤ |weightedSurv w r ord - ∑ v : V, w v * fallingProb (2 * m) r (d v)|) ≤
      (∑ v : V, (w v) ^ 2) / ε ^ 2 := by
  classical
  have h1 := ordProb_mono (d := d) (m := m)
    (P := fun ord ↦ ε ≤ |weightedSurv w r ord - ∑ v : V, w v * fallingProb (2 * m) r (d v)|)
    (Q := fun ord ↦ ε ≤ |weightedSurv w r ord - ordMean (d := d) (m := m) (weightedSurv w r)|)
    fun ord h ↦ by rwa [ordMean_weightedSurv hm]
  exact (h1.trans (ordProb_chebyshev (weightedSurv (d := d) (m := m) w r) hε)).trans
    (div_le_div_of_nonneg_right (ordVar_weightedSurv_le hm hw r) (sq_nonneg ε))

/-- Chebyshev concentration for the unperturbed degree-`j` vertex count `unpertVertCount`. -/
theorem ordProb_unpertVertCount_chebyshev [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) (j r : ℕ) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred (fun ord : StubOrder d m ↦
      ε ≤ |(unpertVertCount ord j r : ℝ) -
        (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j|)] :
    ordProb (d := d) (m := m) (fun ord ↦
        ε ≤ |(unpertVertCount ord j r : ℝ) -
          (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j|) ≤
      (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / ε ^ 2 := by
  classical
  let w : V → ℝ := fun v ↦ if d v = j then 1 else 0
  have hW : ∀ ord : StubOrder d m, weightedSurv w r ord = (unpertVertCount ord j r : ℝ) := by
    intro ord; rw [weightedSurv_def, unpertVertCount_def, ← sum_boole]
    refine sum_congr rfl fun v _ ↦ ?_; dsimp [w]; split_ifs <;> simp_all
  have hmean : ∑ v : V, w v * fallingProb (2 * m) r (d v) =
      (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j := by
    rw [← sum_boole, sum_mul]; refine sum_congr rfl fun v _ ↦ ?_; dsimp [w]; split_ifs <;> simp_all
  have hsq : ∑ v : V, (w v) ^ 2 = (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) := by
    rw [← sum_boole]; refine sum_congr rfl fun v _ ↦ ?_; dsimp [w]; split_ifs <;> norm_num
  have hmono := ordProb_mono (d := d) (m := m)
    (P := fun ord ↦ ε ≤ |(unpertVertCount ord j r : ℝ) -
      (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j|)
    (Q := fun ord ↦ ε ≤ |weightedSurv w r ord - ∑ v : V, w v * fallingProb (2 * m) r (d v)|)
    fun ord h ↦ by rwa [hW ord, hmean]
  exact hmono.trans ((ordProb_weightedSurv_chebyshev hm
    (fun v ↦ by dsimp [w]; split_ifs <;> norm_num) r hε).trans_eq (by rw [hsq]))

/-- Chebyshev concentration for the unperturbed stub count `unpertStubCount`. -/
theorem ordProb_unpertStubCount_chebyshev [DecidableEq V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) (r : ℕ) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred (fun ord : StubOrder d m ↦
      ε ≤ |(unpertStubCount ord r : ℝ) - ∑ v : V, (d v : ℝ) * fallingProb (2 * m) r (d v)|)] :
    ordProb (d := d) (m := m) (fun ord ↦
        ε ≤ |(unpertStubCount ord r : ℝ) - ∑ v : V, (d v : ℝ) * fallingProb (2 * m) r (d v)|) ≤
      ((2 * m : ℝ) * (maxDeg d : ℝ)) / ε ^ 2 := by
  classical
  let w : V → ℝ := fun v ↦ (d v : ℝ)
  have hW : ∀ ord : StubOrder d m, weightedSurv w r ord = (unpertStubCount ord r : ℝ) := by
    intro ord; rw [weightedSurv_def, unpertStubCount_def, Nat.cast_sum]
    refine sum_congr rfl fun v _ ↦ ?_; dsimp [w]; split_ifs <;> simp
  have hsq : ∑ v : V, (w v) ^ 2 ≤ (2 * m : ℝ) * (maxDeg d : ℝ) := by
    have hsum_d : ∑ v : V, (d v : ℝ) = (2 * m : ℝ) := by
      rw [← Nat.cast_sum, ← degreeSequenceSum_def]; exact_mod_cast hm
    calc ∑ v : V, (d v : ℝ) ^ 2
        ≤ ∑ v : V, (d v : ℝ) * (maxDeg d : ℝ) := sum_le_sum fun v _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_maxDeg d v)) (Nat.cast_nonneg _)
      _ = (2 * m : ℝ) * (maxDeg d : ℝ) := by rw [← sum_mul, hsum_d]
  have hmono := ordProb_mono (d := d) (m := m)
    (P := fun ord ↦ ε ≤ |(unpertStubCount ord r : ℝ) -
      ∑ v : V, (d v : ℝ) * fallingProb (2 * m) r (d v)|)
    (Q := fun ord ↦ ε ≤ |weightedSurv w r ord - ∑ v : V, w v * fallingProb (2 * m) r (d v)|)
    fun ord h ↦ by rwa [hW ord]
  exact hmono.trans ((ordProb_weightedSurv_chebyshev hm (fun _ ↦ Nat.cast_nonneg _) r hε).trans
    (div_le_div_of_nonneg_right hsq (sq_nonneg ε)))

end WeightedSurvival

/-! ### 3. Deterministic Finite-Sample PGF Curve Approximation -/

private theorem pmf_toReal_summable (p : PMF ℕ) : Summable (fun j : ℕ ↦ (p j).toReal) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

private theorem pmf_toReal_tsum (p : PMF ℕ) : (∑' j : ℕ, (p j).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun j ↦ p.apply_ne_top j), p.tsum_coe, ENNReal.toReal_one]

private theorem sum_by_degree {V : Type*} [Fintype V] (d : V → ℕ) (f : ℕ → ℝ) (M : ℕ) :
    (∑ v : V, f (d v)) =
      (∑ j ∈ range M, (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * f j) +
        ∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v), f (d v) := by
  classical
  have hpart : (∑ v : V, f (d v)) = (∑ v ∈ univ.filter (fun v : V ↦ d v < M), f (d v)) +
      ∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v), f (d v) := by
    convert (sum_filter_add_sum_filter_not (s := (univ : Finset V))
      (p := fun v ↦ d v < M) (f := fun v ↦ f (d v))).symm using 2
    congr 1; ext v; simp [not_lt]
  rw [hpart]; congr 1
  have hfiber : ∑ v ∈ univ.filter (fun v : V ↦ d v < M), f (d v) =
      ∑ j ∈ range M, ∑ v ∈ univ.filter (fun v : V ↦ d v = j), f (d v) := by
    rw [← sum_biUnion]
    · congr 1; ext v; simp
    · intro _ _ _ _ hne; exact disjoint_left.mpr fun v h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [hfiber]
  refine sum_congr rfl fun j _ ↦ (sum_congr rfl fun v hv ↦ by
    rw [(mem_filter.mp hv).2]).trans (by simp)

private theorem abs_fallingProb_sub_pow_le {N r k : ℕ} (hN : 0 < N) (hr : r ≤ N) :
    |fallingProb N r k - (((N - r : ℕ) : ℝ) / (N : ℝ)) ^ k| ≤ (k : ℝ) ^ 2 / (N : ℝ) := by
  rw [Nat.cast_sub hr, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (fallingProb_le_pow hN hr))]
  exact pow_sub_fallingProb_le hN hr

private theorem exists_tail_lt {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha : Summable a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, (∑' j : ℕ, a j) - (∑ j ∈ range M, a j) < δ := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ha.hasSum.tendsto_sum_nat δ hδ
  have hdist := hM M le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ha.sum_le_tsum (range M) fun j _ ↦ ha_nn j))]
    at hdist
  exact ⟨M, by linarith⟩

private theorem head_fallingProb_err_le {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (hm : degreeSequenceSum d = 2 * m) (hm1 : 1 ≤ m) (hV1 : 1 ≤ Fintype.card V)
    (p : PMF ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) {M : ℕ} {η ε : ℝ} (hη_pos : 0 < η) (hε : 0 < ε)
    (hη_c : ∑ j ∈ (range M).erase 0, (p j).toReal ≠ 0 →
      η ≤ (∑ j ∈ (range M).erase 0, (p j).toReal) / (2 * ((M : ℝ) + 1)))
    (hN_c : ∑ j ∈ (range M).erase 0, (p j).toReal ≠ 0 →
      8 * (M : ℝ) ^ 2 * (∑ j ∈ (range M).erase 0, w j * (p j).toReal) /
        ((∑ j ∈ (range M).erase 0, (p j).toReal) * ε) < (Fintype.card V : ℝ))
    (hdeg : ∀ j < M,
      |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) - (p j).toReal| < η)
    {r : ℕ} (hr : r ≤ 2 * m) :
    |∑ j ∈ range M, w j * (p j).toReal *
      (fallingProb (2 * m) r j - (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j)| ≤ ε / 4 := by
  let c := ∑ j ∈ (range M).erase 0, (p j).toReal
  let W := ∑ j ∈ (range M).erase 0, w j * (p j).toReal
  let n : ℝ := (Fintype.card V : ℝ); let s : ℝ := ((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)
  have hc_nn : 0 ≤ c := sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hVpos : (0 : ℝ) < n := Nat.cast_pos.mpr hV1
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hdrop0 : ∑ j ∈ range M, |w j * (p j).toReal * (fallingProb (2 * m) r j - s ^ j)| =
      ∑ j ∈ (range M).erase 0, |w j * (p j).toReal * (fallingProb (2 * m) r j - s ^ j)| := by
    by_cases h0 : (0 : ℕ) ∈ range M
    · rw [← add_sum_erase _ _ h0]; simp [fallingProb_zero]
    · rw [erase_eq_of_notMem h0]
  rw [hdrop0]
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have h0 := (sum_eq_zero_iff_of_nonneg (s := (range M).erase 0)
      fun _ _ ↦ ENNReal.toReal_nonneg).mp hc0.symm
    rw [sum_eq_zero fun j hj ↦ by simp [h0 j hj]]; linarith
  · have h2m_lb : (c / 2) * n ≤ (2 * m : ℝ) := by
      have hdeg_eq : (∑ v : V, (d v : ℝ)) = (2 * m : ℝ) := by
        rw [← Nat.cast_sum, ← degreeSequenceSum_def]; exact_mod_cast hm
      have hsum_ge : ∑ j ∈ (range M).erase 0,
          (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) ≤ (2 * m : ℝ) := by
        have := sum_by_degree d (fun j ↦ (j : ℝ)) M
        have hnn : 0 ≤ ∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v), (d v : ℝ) :=
          sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        calc _ ≤ ∑ j ∈ (range M).erase 0, (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * (j : ℝ) :=
              sum_le_sum fun j hj ↦ le_mul_of_one_le_right (Nat.cast_nonneg _)
                (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (ne_of_mem_erase hj)))
          _ ≤ ∑ j ∈ range M, (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * (j : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ by positivity
          _ ≤ (2 * m : ℝ) := by linarith
      have hcard_le : (#((range M).erase 0) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (card_le_card (erase_subset 0 (range M))).trans_eq (card_range M)
      have hdiff_le : c - ∑ j ∈ (range M).erase 0,
          (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n ≤ (M : ℝ) * η := by
        dsimp [c]; rw [← sum_sub_distrib]
        calc _ ≤ ∑ _j ∈ (range M).erase 0, η := sum_le_sum fun j hj ↦ by
              linarith [(abs_lt.mp (hdeg j (mem_range.mp (mem_of_mem_erase hj)))).1]
          _ ≤ (M : ℝ) * η := by
            rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_le hη_pos.le
      have hMη : (M : ℝ) * η ≤ c / 2 := by
        calc (M : ℝ) * η ≤ ((M : ℝ) + 1) * (c / (2 * ((M : ℝ) + 1))) :=
              mul_le_mul (by linarith) (hη_c hc_pos.ne') hη_pos.le (by positivity)
          _ = c / 2 := by field_simp
      have hdiv_eq : (∑ j ∈ (range M).erase 0, (#(univ.filter (fun v : V ↦ d v = j)) : ℝ)) / n =
          ∑ j ∈ (range M).erase 0, (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n := sum_div _ _ _
      exact ((le_div_iff₀ hVpos).mp (by linarith)).trans hsum_ge
    have h8 := (div_lt_iff₀ (mul_pos hc_pos hε)).mp (hN_c hc_pos.ne')
    calc _ ≤ ∑ j ∈ (range M).erase 0, w j * (p j).toReal * ((M : ℝ) ^ 2 / (2 * m : ℝ)) :=
          sum_le_sum fun j hj ↦ by
            have hjM : (j : ℝ) ≤ (M : ℝ) :=
              Nat.cast_le.mpr (mem_range.mp (mem_of_mem_erase hj)).le
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hw j) ENNReal.toReal_nonneg)]
            have habs : |fallingProb (2 * m) r j - s ^ j| ≤ (j : ℝ) ^ 2 / (2 * m : ℝ) := by
              simpa [s] using abs_fallingProb_sub_pow_le (N := 2 * m) (k := j) (by omega) hr
            refine mul_le_mul_of_nonneg_left (habs.trans (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hjM 2) h2m_pos.le))
              (mul_nonneg (hw j) ENNReal.toReal_nonneg)
      _ = (M : ℝ) ^ 2 * W / (2 * m : ℝ) := by rw [← sum_mul]; ring
      _ ≤ ε / 4 := by rw [div_le_iff₀ h2m_pos]; nlinarith

private theorem approx_weighted_pgf (p : PMF ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hwsumm : Summable (fun j : ℕ ↦ w j * (p j).toReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (η : ℝ) (N₀ : ℕ), 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {m : ℕ},
        N₀ ≤ Fintype.card V → degreeSequenceSum d = 2 * m → 1 ≤ m →
        (∀ j < M,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
            (p j).toReal| < η) →
        |(∑ v : V, w (d v)) / (Fintype.card V : ℝ) - ∑' j : ℕ, w j * (p j).toReal| < η →
        ∀ r ≤ 2 * m,
          |(∑ v : V, w (d v) * fallingProb (2 * m) r (d v)) / (Fintype.card V : ℝ) -
            ∑' j : ℕ, w j * (p j).toReal *
              (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j| < ε := by
  let μw := ∑' j : ℕ, w j * (p j).toReal
  obtain ⟨M, hM⟩ := exists_tail_lt (fun j ↦ mul_nonneg (hw j) ENNReal.toReal_nonneg)
    hwsumm (by linarith : 0 < ε / 8)
  let S := ∑ j ∈ range M, w j; have hS_nn : 0 ≤ S := sum_nonneg fun j _ ↦ hw j
  let c := ∑ j ∈ (range M).erase 0, (p j).toReal
  have hc_nn : 0 ≤ c := sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  let η0 := ε / (4 * (1 + 2 * S)); have hη0_pos : 0 < η0 := div_pos hε (by positivity)
  let η := if c = 0 then η0 else min (c / (2 * ((M : ℝ) + 1))) η0
  have hη_pos : 0 < η := by
    dsimp [η]; split_ifs with hc
    · exact hη0_pos
    · exact lt_min (div_pos (lt_of_le_of_ne hc_nn (Ne.symm hc)) (by positivity)) hη0_pos
  have hη_le0 : η ≤ η0 := by dsimp [η]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]
  let W := ∑ j ∈ (range M).erase 0, w j * (p j).toReal
  let B := if c = 0 then 0 else 8 * (M : ℝ) ^ 2 * W / (c * ε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
  refine ⟨M, η, max N₀ 1, hη_pos, fun {V} _ _ {d} {m} hN hm hm1 hdeg hsum r hr ↦ ?_⟩
  have hN₀' : N₀ ≤ Fintype.card V := (le_max_left N₀ 1).trans hN
  have hV1 : 1 ≤ Fintype.card V := (le_max_right N₀ 1).trans hN
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV1
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  let n : ℝ := (Fintype.card V : ℝ); let s : ℝ := ((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [div_le_one h2m_pos]; exact_mod_cast Nat.sub_le (2 * m) r
  have hsumm_s : Summable (fun j : ℕ ↦ w j * (p j).toReal * s ^ j) :=
    hwsumm.of_nonneg_of_le (fun j ↦ mul_nonneg (mul_nonneg (hw j) ENNReal.toReal_nonneg)
      (pow_nonneg hs0 j)) (fun j ↦ mul_le_of_le_one_right
        (mul_nonneg (hw j) ENNReal.toReal_nonneg) (pow_le_one₀ hs0 hs1))
  let tailEmp := (∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v), w (d v)) / n
  have htailEmp_lt : tailEmp < ε / 8 + (1 + S) * η := by
    have hsum_eq : ∑ j ∈ range M, w j * ((#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n) =
        (∑ j ∈ range M, (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * w j) / n := by
      rw [sum_div]; exact sum_congr rfl fun _ _ ↦ by ring
    have h1 : tailEmp = (∑ v : V, w (d v)) / n -
        ∑ j ∈ range M, w j * ((#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n) := by
      dsimp [tailEmp]; rw [hsum_eq, ← sub_div]; congr 1; linarith [sum_by_degree d w M]
    have h3 : ∑ j ∈ range M, w j * ((p j).toReal -
          (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n) ≤ S * η :=
      (sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (by linarith [(abs_lt.mp (hdeg j (mem_range.mp hj))).1])
          (hw j)).trans_eq (sum_mul _ _ _).symm
    simp_rw [mul_sub, sum_sub_distrib] at h3; linarith [(abs_lt.mp hsum).2]
  have htailEmp_wt :
      (∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v), w (d v) * fallingProb (2 * m) r (d v)) / n ≤
        tailEmp := div_le_div_of_nonneg_right
    (sum_le_sum fun v _ ↦ mul_le_of_le_one_right (hw (d v)) (fallingProb_le_one _ _ _)) hVpos.le
  let tailLim := (∑' j : ℕ, w j * (p j).toReal * s ^ j) - ∑ j ∈ range M, w j * (p j).toReal * s ^ j
  have htailLim_nn : 0 ≤ tailLim := sub_nonneg.mpr (hsumm_s.sum_le_tsum (range M) fun j _ ↦
    mul_nonneg (mul_nonneg (hw j) ENNReal.toReal_nonneg) (pow_nonneg hs0 j))
  have htailLim_lt : tailLim < ε / 8 := by
    refine (?_ : tailLim ≤ μw - ∑ j ∈ range M, w j * (p j).toReal).trans_lt hM
    rw [show tailLim = ∑' k : ℕ, w (k + M) * (p (k + M)).toReal * s ^ (k + M) by
      dsimp [tailLim]; linarith [hsumm_s.sum_add_tsum_nat_add M],
      show μw - ∑ j ∈ range M, w j * (p j).toReal = ∑' k : ℕ, w (k + M) * (p (k + M)).toReal by
      dsimp [μw]; linarith [hwsumm.sum_add_tsum_nat_add M]]
    exact (hsumm_s.comp_injective (add_left_injective M)).tsum_le_tsum
      (fun _ ↦ mul_le_of_le_one_right (mul_nonneg (hw _) ENNReal.toReal_nonneg)
        (pow_le_one₀ hs0 hs1)) (hwsumm.comp_injective (add_left_injective M))
  have hhead_fp := head_fallingProb_err_le hm hm1 hV1 p w hw hη_pos hε
    (fun hc ↦ by dsimp [η, c]; simp only [hc, ↓reduceIte]; exact min_le_left _ _)
    (fun hc ↦ by
      have hBeq : B = 8 * (M : ℝ) ^ 2 * W / (c * ε) := by dsimp [B, c]; simp only [hc, ↓reduceIte]
      exact hBeq ▸ hN₀.trans_le (Nat.cast_le.mpr hN₀')) hdeg hr
  let headEmp := (∑ j ∈ range M, (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) *
    (w j * fallingProb (2 * m) r j)) / n
  let headLim := ∑ j ∈ range M, w j * (p j).toReal * s ^ j
  have hhead_le : |headEmp - headLim| ≤ S * η + ε / 4 := by
    have hdiff : headEmp - headLim =
        (∑ j ∈ range M, w j * ((#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n - (p j).toReal) *
          fallingProb (2 * m) r j) +
        ∑ j ∈ range M, w j * (p j).toReal * (fallingProb (2 * m) r j - s ^ j) := by
      dsimp [headEmp, headLim]; rw [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) hhead_fp)
    exact (sum_le_sum fun j hj ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hw j), abs_of_nonneg (fallingProb_nonneg _ _ _)]
      exact (mul_le_of_le_one_right (mul_nonneg (hw j) (abs_nonneg _))
        (fallingProb_le_one _ _ _)).trans
        (mul_le_mul_of_nonneg_left (hdeg j (mem_range.mp hj)).le (hw j))).trans_eq
      (sum_mul _ _ _).symm
  have hη2 : (1 + 2 * S) * η ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left hη_le0 (by linarith)).trans_eq (by dsimp [η0]; field_simp)
  have htotal_eq : (∑ v : V, w (d v) * fallingProb (2 * m) r (d v)) / n -
      ∑' j : ℕ, w j * (p j).toReal * s ^ j = (headEmp - headLim) +
      ((∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v), w (d v) * fallingProb (2 * m) r (d v)) / n -
        tailLim) := by
    have h1 : (∑ v : V, w (d v) * fallingProb (2 * m) r (d v)) / n = headEmp +
        (∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v), w (d v) * fallingProb (2 * m) r (d v)) / n := by
      dsimp [headEmp]; rw [sum_by_degree d (fun j ↦ w j * fallingProb (2 * m) r j) M, add_div]
    rw [h1]; dsimp [tailLim, headLim]; ring
  have htail_abs : |(∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v),
      w (d v) * fallingProb (2 * m) r (d v)) / n - tailLim| ≤ tailEmp + tailLim := by
    have hnn1 : 0 ≤ (∑ v ∈ univ.filter (fun v : V ↦ M ≤ d v),
        w (d v) * fallingProb (2 * m) r (d v)) / n :=
      div_nonneg (sum_nonneg fun v _ ↦ mul_nonneg (hw (d v)) (fallingProb_nonneg _ _ _)) hVpos.le
    rw [abs_le]; constructor <;> linarith
  rw [htotal_eq]; exact (abs_add_le _ _).trans_lt (by linarith)

/-- Uniform deterministic finite-sample approximation of the expected unperturbed stub fraction
by the PGF derivative curve $s \mapsto \sum_j j\, p_j\, s^j$. -/
theorem approx_unpertStubMean (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (η : ℝ) (N₀ : ℕ), 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {m : ℕ},
        N₀ ≤ Fintype.card V → degreeSequenceSum d = 2 * m → 1 ≤ m →
        (∀ j < M,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
            (p j).toReal| < η) →
        |(degreeSequenceSum d : ℝ) / (Fintype.card V : ℝ) -
          ∑' j : ℕ, (j : ℝ) * (p j).toReal| < η →
        ∀ r ≤ 2 * m,
          |(∑ v : V, (d v : ℝ) * fallingProb (2 * m) r (d v)) / (Fintype.card V : ℝ) -
            ∑' j : ℕ, (j : ℝ) * (p j).toReal *
              (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j| < ε := by
  obtain ⟨M, η, N₀, hη, h⟩ := approx_weighted_pgf p (fun j ↦ (j : ℝ)) Nat.cast_nonneg hmean hε
  exact ⟨M, η, N₀, hη, fun hN hm hm1 hdeg hsum r hr ↦
    h hN hm hm1 hdeg (by simpa [degreeSequenceSum_def, Nat.cast_sum] using hsum) r hr⟩

/-- Uniform deterministic finite-sample approximation of the expected unperturbed degree-`j`
vertex fraction by $p_j s^j$. -/
theorem approx_unpertVertMean (p : PMF ℕ) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {m : ℕ},
        N₀ ≤ Fintype.card V → degreeSequenceSum d = 2 * m → 1 ≤ m →
        |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
          (p j).toReal| < η →
        ∀ r ≤ 2 * m,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j /
              (Fintype.card V : ℝ) -
            (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j| < ε := by
  by_cases hj0 : j = 0
  · subst hj0; exact ⟨ε, 1, hε, fun _ _ _ hdeg _ _ ↦ by simpa [fallingProb_zero] using hdeg⟩
  · rcases (ENNReal.toReal_nonneg (a := p j)).eq_or_lt with hp0 | hp_pos
    · refine ⟨ε, 1, hε, fun {V} _ _ {d} {m} hN _ _ hdeg r _ ↦ ?_⟩
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← hp0, zero_mul, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (fallingProb_nonneg _ _ _)) hVpos.le), mul_div_right_comm]
      rw [← hp0, sub_zero, abs_of_nonneg (by positivity)] at hdeg
      exact (mul_le_of_le_one_right (by positivity) (fallingProb_le_one _ _ _)).trans_lt hdeg
    · let η := min ((p j).toReal / 2) (ε / 2)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * (j : ℝ) ^ 2 / ε)
      refine ⟨η, max N₀ 1, lt_min (by linarith) (by linarith),
        fun {V} _ _ {d} {m} hN hm hm1 hdeg r hr ↦ ?_⟩
      have hN₀' : N₀ ≤ Fintype.card V := (le_max_left N₀ 1).trans hN
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN))
      have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
      let n : ℝ := (Fintype.card V : ℝ); let s : ℝ := ((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)
      have h2m_lb : ((p j).toReal / 2) * n < (2 * m : ℝ) := by
        have hnj_lb : (p j).toReal / 2 < (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n := by
          linarith [(abs_lt.mp (hdeg.trans_le (min_le_left _ _))).1]
        have hdeg_eq : (∑ v : V, (d v : ℝ)) = (2 * m : ℝ) := by
          rw [← Nat.cast_sum, ← degreeSequenceSum_def]; exact_mod_cast hm
        have := sum_by_degree d (fun k ↦ (k : ℝ)) (j + 1)
        have hterm := single_le_sum (f := fun k ↦ (#(univ.filter (fun v : V ↦ d v = k)) : ℝ) *
          (k : ℝ)) (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self j))
        have hnn : 0 ≤ ∑ v ∈ univ.filter (fun v : V ↦ j + 1 ≤ d v), (d v : ℝ) :=
          sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hge : (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) ≤ (2 * m : ℝ) :=
          (le_mul_of_one_le_right (Nat.cast_nonneg _)
            (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj0))).trans (by linarith)
        linarith [(lt_div_iff₀ hVpos).mp hnj_lb]
      have h1 : |((#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n - (p j).toReal) *
          fallingProb (2 * m) r j| < ε / 2 := by
        rw [abs_mul, abs_of_nonneg (fallingProb_nonneg _ _ _)]
        exact ((mul_le_of_le_one_right (abs_nonneg _) (fallingProb_le_one _ _ _)).trans_lt
          hdeg).trans_le (min_le_right _ _)
      have h2 : |(p j).toReal * (fallingProb (2 * m) r j - s ^ j)| ≤ ε / 2 := by
        rw [abs_mul, abs_of_nonneg hp_pos.le]
        have habs : |fallingProb (2 * m) r j - s ^ j| ≤ (j : ℝ) ^ 2 / (2 * m : ℝ) := by
          simpa [s] using abs_fallingProb_sub_pow_le (N := 2 * m) (k := j) (by omega) hr
        have h4 := (div_lt_iff₀ hε).mp (hN₀.trans_le (Nat.cast_le.mpr hN₀'))
        exact ((mul_le_mul_of_nonneg_left habs hp_pos.le).trans_eq (mul_div_assoc _ _ _).symm).trans
          (by rw [div_le_iff₀ h2m_pos]; nlinarith)
      rw [show (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j / n -
        (p j).toReal * s ^ j = ((#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / n - (p j).toReal) *
          fallingProb (2 * m) r j + (p j).toReal * (fallingProb (2 * m) r j - s ^ j) by ring]
      exact (abs_add_le _ _).trans_lt (by linarith)

/-- Uniform deterministic finite-sample approximation of the expected total unperturbed vertex
fraction by the PGF curve $s \mapsto \sum_j p_j s^j$. -/
theorem approx_unpertTotalVertMean (p : PMF ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (η : ℝ) (N₀ : ℕ), 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {m : ℕ},
        N₀ ≤ Fintype.card V → degreeSequenceSum d = 2 * m → 1 ≤ m →
        (∀ j < M,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
            (p j).toReal| < η) →
        ∀ r ≤ 2 * m,
          |(∑ v : V, fallingProb (2 * m) r (d v)) / (Fintype.card V : ℝ) -
            ∑' j : ℕ, (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j| < ε := by
  obtain ⟨M, η, N₀, hη, h⟩ := approx_weighted_pgf p (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (by simpa using pmf_toReal_summable p) hε
  refine ⟨M, η, max N₀ 1, hη, fun {V} _ _ {d} {m} hN hm hm1 hdeg r hr ↦ ?_⟩
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN))
  have hsum : |(∑ _v : V, (1 : ℝ)) / (Fintype.card V : ℝ) -
      ∑' j : ℕ, (1 : ℝ) * (p j).toReal| < η := by
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul, pmf_toReal_tsum p,
      div_self hVpos.ne', sub_self, abs_zero]; exact hη
  simpa using h ((le_max_left N₀ 1).trans hN) hm hm1 hdeg hsum r hr

/-! ### 4. Exponentially Tilted Subcritical Degree Distribution -/

private theorem pmf_pow_summable (p : PMF ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ (p j).toReal * ξ ^ j) :=
  (pmf_toReal_summable p).of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (pow_nonneg hξ.1.le _)) (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
      (pow_le_one₀ hξ.1.le hξ.2.le))

/-- The PGF normalization constant $g(\xi) = \sum_{j = 0}^\infty p_j \xi^j$ is strictly positive
when $p_1 > 0$ and $\xi \in (0, 1)$. -/
theorem pgf_pos_of_pos_one (p : PMF ℕ) {ξ : ℝ} (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∑' j : ℕ, (p j).toReal * ξ ^ j :=
  (mul_pos (ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1)) (by simpa using hξ.1)).trans_le
    ((pmf_pow_summable p hξ).le_tsum 1 fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hξ.1.le _))

/-- The PGF normalization constant $g(\xi) = \sum_{j = 0}^\infty p_j \xi^j$ is at most `1` for
$\xi \in (0, 1)$. -/
theorem pgf_le_one (p : PMF ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' j : ℕ, (p j).toReal * ξ ^ j) ≤ 1 :=
  ((pmf_pow_summable p hξ).tsum_le_tsum (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
    (pow_le_one₀ hξ.1.le hξ.2.le)) (pmf_toReal_summable p)).trans_eq (pmf_toReal_tsum p)

/-- Exponentially tilted degree distribution $q_j = p_j \xi^j / \sum_k p_k \xi^k$ on `ℕ`. -/
noncomputable def tiltedPMF (p : PMF ℕ) (ξ : ℝ) (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    PMF ℕ :=
  ⟨fun j ↦ ENNReal.ofReal ((p j).toReal * ξ ^ j / ∑' k : ℕ, (p k).toReal * ξ ^ k), by
    have hξ0 : 0 < ξ := hξ.1; have hg_pos := pgf_pos_of_pos_one p hp1 hξ
    have htsum_enn : (∑' j : ℕ, ENNReal.ofReal ((p j).toReal * ξ ^ j /
        ∑' k : ℕ, (p k).toReal * ξ ^ k)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((pmf_pow_summable p hξ).div_const _), tsum_div_const, div_self hg_pos.ne',
        ENNReal.ofReal_one]
    rw [← htsum_enn]; exact CompleteLattice.summable.hasSum⟩

theorem tiltedPMF_apply (p : PMF ℕ) (ξ : ℝ) (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    tiltedPMF p ξ hp1 hξ j =
      ENNReal.ofReal ((p j).toReal * ξ ^ j / ∑' k : ℕ, (p k).toReal * ξ ^ k) := by rfl

@[simp] theorem tiltedPMF_apply_toReal (p : PMF ℕ) (ξ : ℝ) (hp1 : 0 < p 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    (tiltedPMF p ξ hp1 hξ j).toReal =
      (p j).toReal * ξ ^ j / ∑' k : ℕ, (p k).toReal * ξ ^ k := by
  have hξ0 : 0 < ξ := hξ.1; have hg_pos := pgf_pos_of_pos_one p hp1 hξ
  rw [tiltedPMF_apply, ENNReal.toReal_ofReal (by positivity)]

theorem tiltedPMF_one_pos (p : PMF ℕ) (ξ : ℝ) (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < tiltedPMF p ξ hp1 hξ 1 := by
  rw [tiltedPMF_apply, ENNReal.ofReal_pos]
  exact div_pos (mul_pos (ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1)) (by simpa using hξ.1))
    (pgf_pos_of_pos_one p hp1 hξ)

private theorem pmf_toReal_le_one (p : PMF ℕ) (j : ℕ) : (p j).toReal ≤ 1 := by
  have hle : p j ≤ 1 := by
    rw [← p.tsum_coe]; exact CompleteLattice.summable.le_tsum j fun _ _ ↦ bot_le
  exact ((ENNReal.toReal_le_toReal (p.apply_ne_top j) ENNReal.one_ne_top).mpr hle).trans_eq
    ENNReal.toReal_one

private theorem summable_pow_mul_pmf_pow (p : PMF ℕ) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ k * (p j).toReal * r ^ j) := by
  refine (summable_pow_mul_geometric_of_norm_lt_one k
    (by rw [Real.norm_of_nonneg hr0]; exact hr1)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  calc (j : ℝ) ^ k * (p j).toReal * r ^ j = (j : ℝ) ^ k * r ^ j * (p j).toReal := by ring
    _ ≤ (j : ℝ) ^ k * r ^ j := mul_le_of_le_one_right (by positivity) (pmf_toReal_le_one p j)

/-- The tilted distribution has finite second moment. -/
theorem tiltedPMF_summable_sq (p : PMF ℕ) (ξ : ℝ) (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (tiltedPMF p ξ hp1 hξ j).toReal) := by
  have hrew : (fun j : ℕ ↦ (j : ℝ) ^ 2 * (tiltedPMF p ξ hp1 hξ j).toReal) =
      fun j : ℕ ↦ ((j : ℝ) ^ 2 * (p j).toReal * ξ ^ j) / ∑' k : ℕ, (p k).toReal * ξ ^ k := by
    ext j; rw [tiltedPMF_apply_toReal]; ring
  rw [hrew]; exact (summable_pow_mul_pmf_pow p 2 hξ.1.le hξ.2).div_const _

/-- The tilted distribution has finite first moment. -/
theorem tiltedPMF_summable_mean (p : PMF ℕ) (ξ : ℝ) (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * (tiltedPMF p ξ hp1 hξ j).toReal) := by
  refine (tiltedPMF_summable_sq p ξ hp1 hξ).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
    mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rcases j with _ | j <;> [simp; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr (Nat.succ_pos j)]]

/-- Exact mean of `tiltedPMF` at a fixed point of the size-biased PGF equation
$\sum_j j\, p_j\, \xi^{j - 1} = \mu\, \xi$. -/
theorem tiltedPMF_mean (p : PMF ℕ) (ξ : ℝ) (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (∑' j : ℕ, (j : ℝ) * (p j).toReal * ξ ^ (j - 1)) =
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ) :
    (∑' j : ℕ, (j : ℝ) * (tiltedPMF p ξ hp1 hξ j).toReal) =
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ ^ 2 / ∑' k : ℕ, (p k).toReal * ξ ^ k := by
  have hrew : (fun j : ℕ ↦ (j : ℝ) * (tiltedPMF p ξ hp1 hξ j).toReal) =
      fun j : ℕ ↦ ((j : ℝ) * (p j).toReal * ξ ^ (j - 1)) *
        (ξ / ∑' k : ℕ, (p k).toReal * ξ ^ k) := by
    ext j; rw [tiltedPMF_apply_toReal]
    rcases j with _ | j <;> [simp; (simp only [Nat.add_sub_cancel, pow_succ]; ring)]
  rw [hrew, tsum_mul_right, hfix]; ring

/-- At the largest fixed point $\xi \in (0, 1)$ where $\sum_j j\, p_j\, s^{j - 1} < \mu s$ on
$(\xi, 1)$, the tilted degree distribution `tiltedPMF` is non-supercritical:
$\sum_{j \ge 3} j(j - 2)\, q_j \le q_1$. -/
theorem tiltedPMF_not_supercritical (p : PMF ℕ) (ξ : ℝ) (hp1 : 0 < p 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (∑' j : ℕ, (j : ℝ) * (p j).toReal * ξ ^ (j - 1)) =
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ)
    (hneg : ∀ s ∈ Set.Ioo ξ 1,
      (∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ (j - 1)) <
        (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s) :
    ¬ (tiltedPMF p ξ hp1 hξ 1 <
      ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * tiltedPMF p ξ hp1 hξ j else 0) := by
  have hξ0 : 0 < ξ := hξ.1
  let μ := ∑' j : ℕ, (j : ℝ) * (p j).toReal; let gξ := ∑' k : ℕ, (p k).toReal * ξ ^ k
  have hg_pos : 0 < gξ := pgf_pos_of_pos_one p hp1 hξ
  let r := (ξ + 1) / 2
  have hξr : ξ < r := by dsimp [r]; linarith [hξ.2]
  have hr0 : 0 < r := hξ0.trans hξr; have hr1 : r < 1 := by dsimp [r]; linarith [hξ.2]
  let g : ℕ → ℝ → ℝ := fun j s ↦ (j : ℝ) * (p j).toReal * s ^ (j - 1)
  let g' : ℕ → ℝ → ℝ := fun j s ↦ (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal * s ^ (j - 2)
  let u : ℕ → ℝ := fun j ↦ (j : ℝ) ^ 2 * r ^ (j - 2)
  have hu : Summable u := by
    refine ((summable_pow_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)).mul_right (r⁻¹ ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ ?_
    rcases j with _ | _ | j
    · simp [u]
    · calc u 1 = 1 := by simp [u]
        _ ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
        _ = ((1 : ℕ) : ℝ) ^ 2 * r ^ 1 * r⁻¹ ^ 2 := by push_cast; field_simp
    · have hpow : r ^ (j + 2) * r⁻¹ ^ 2 = r ^ j := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow, mul_one]
      dsimp [u]; simp only [show j + 2 - 2 = j by omega]; rw [mul_assoc, hpow]
  have hg_deriv : ∀ j y, y ∈ Set.Ioo (-r) r → HasDerivAt (g j) (g' j y) y := fun j y _ ↦ by
    rcases j with _ | _ | j
    · simpa [g, g'] using hasDerivAt_const y (0 : ℝ)
    · simpa [g, g'] using hasDerivAt_const y (p 1).toReal
    · convert (hasDerivAt_pow (j + 1) y).const_mul (((j + 2 : ℕ) : ℝ) * (p (j + 2)).toReal) using 1
      · rfl
      · change ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (p (j + 2)).toReal * y ^ j = _
        simp only [Nat.add_sub_cancel]; push_cast; ring
  have hg'_bound : ∀ j y, y ∈ Set.Ioo (-r) r → ‖g' j y‖ ≤ u j := fun j y hy ↦ by
    rw [Real.norm_eq_abs]; dsimp [g', u]
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg j),
      abs_of_nonneg ENNReal.toReal_nonneg]
    have hjj : (j : ℝ) * |(j : ℝ) - 1| ≤ (j : ℝ) ^ 2 := by
      rcases j with _ | j <;> [simp; (rw [abs_of_nonneg (by push_cast; linarith)]; nlinarith)]
    simpa [mul_one] using mul_le_mul (mul_le_mul hjj (pmf_toReal_le_one p j) ENNReal.toReal_nonneg
      (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (j - 2))
      (by positivity) (by positivity)
  have hξ_mem : ξ ∈ Set.Ioo (-r) r := ⟨by linarith, hξr⟩
  have hf_deriv : HasDerivAt (fun s : ℝ ↦ (∑' j : ℕ, g j s) - μ * s)
      ((∑' j : ℕ, g' j ξ) - μ) ξ :=
    (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg_deriv hg'_bound
      ⟨by linarith, hr0⟩ (summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by
        rcases j with _ | _ | j <;> [simp [g]; simp at hj; simp [g, zero_pow (Nat.succ_ne_zero j)]])
      hξ_mem).sub (by simpa using (hasDerivAt_id ξ).const_mul μ)
  have hderiv_nonpos : (∑' j : ℕ, g' j ξ) - μ ≤ 0 := by
    have hcont : Continuous (fun s : ℝ ↦ s - ξ) := continuous_id.sub continuous_const
    have hcomp : Filter.Tendsto (fun s : ℝ ↦ s - ξ) (𝓝[>] ξ) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa [sub_self] using (hcont.tendsto ξ).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs⟩
    refine le_of_tendsto (hf_deriv.tendsto_slope_zero_right.comp hcomp) ?_
    filter_upwards [Ioo_mem_nhdsGT hξ.2] with s hs
    simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_pos.mpr hs.1).le)
      (by linarith [sub_eq_zero.mpr hfix, sub_neg.mpr (hneg s hs)])
  have hsumm_g' : Summable (fun j : ℕ ↦ g' j ξ) :=
    Summable.of_norm_bounded hu fun j ↦ hg'_bound j ξ hξ_mem
  have hsumm_g : Summable (fun j : ℕ ↦ g j ξ) :=
    ((summable_pow_mul_pmf_pow p 1 hξ0.le hξ.2).mul_right ξ⁻¹).of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ by
        rcases j with _ | j <;>
          [simp [g]; (dsimp [g]; rw [pow_one, pow_succ]; exact le_of_eq (by field_simp))]
  have hsum_j2 : (∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 2) * (tiltedPMF p ξ hp1 hξ j).toReal) ≤ 0 := by
    have hrew : (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 2) * (tiltedPMF p ξ hp1 hξ j).toReal) =
        fun j : ℕ ↦ (g' j ξ * (ξ ^ 2 / gξ)) - (g j ξ * (ξ / gξ)) := by
      ext j; rw [tiltedPMF_apply_toReal]
      rcases j with _ | _ | j
      · simp [g, g']
      · dsimp [g, g', gξ]; ring
      · dsimp [g, g', gξ]; simp only [show j + 2 - 2 = j by omega]
        rw [pow_add ξ j 2, pow_succ ξ j]; push_cast; ring
    rw [hrew, (hsumm_g'.mul_right _).tsum_sub (hsumm_g.mul_right _),
      tsum_mul_right, tsum_mul_right, hfix,
      show (∑' j : ℕ, g' j ξ) * (ξ ^ 2 / gξ) - μ * ξ * (ξ / gξ) =
        ((∑' j : ℕ, g' j ξ) - μ) * (ξ ^ 2 / gξ) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hderiv_nonpos (by positivity)
  let a : ℕ → ℝ := fun j ↦
    if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ) * (tiltedPMF p ξ hp1 hξ j).toReal else 0
  have ha_summ : Summable a := by
    refine (tiltedPMF_summable_sq p ξ hp1 hξ).of_nonneg_of_le
      (fun j ↦ by dsimp [a]; split_ifs <;> positivity) fun j ↦ ?_
    dsimp [a]; split_ifs with hj
    · have hle : ((j * (j - 2) : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by
        simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_left j (Nat.sub_le j 2))
      exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
    · positivity
  have hreal_le : (∑' j : ℕ, a j) ≤ (tiltedPMF p ξ hp1 hξ 1).toReal := by
    have hpoint : (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 2) * (tiltedPMF p ξ hp1 hξ j).toReal) =
        fun j : ℕ ↦ a j - if j = 1 then (tiltedPMF p ξ hp1 hξ 1).toReal else 0 := by
      ext j; rcases j with _ | _ | _ | j <;> [simp [a]; (simp [a]; ring); simp [a];
        (simp only [a, show 3 ≤ j + 3 by omega, show j + 3 ≠ 1 by omega, ↓reduceIte, sub_zero,
          Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ j + 3)]; push_cast; ring)]
    have hite := hasSum_ite_eq 1 (tiltedPMF p ξ hp1 hξ 1).toReal
    rw [hpoint, ha_summ.tsum_sub hite.summable, hite.tsum_eq] at hsum_j2; linarith
  have henn_eq : (∑' j : ℕ,
      if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * tiltedPMF p ξ hp1 hξ j else 0) =
      ENNReal.ofReal (∑' j : ℕ, a j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by dsimp [a]; split_ifs <;> positivity) ha_summ]
    refine tsum_congr fun j ↦ ?_; dsimp [a]; split_ifs with hj
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal ((tiltedPMF p ξ hp1 hξ).apply_ne_top j)]
    · simp
  rw [not_lt, henn_eq]
  exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq
    (ENNReal.ofReal_toReal ((tiltedPMF p ξ hp1 hξ).apply_ne_top 1))

end PaperLib.ProbabilityTheory.ConfigurationModel
