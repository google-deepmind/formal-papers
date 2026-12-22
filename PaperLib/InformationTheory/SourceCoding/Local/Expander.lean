module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unbalanced Bipartite Expanders and Zero-Error Sparse-Vector Compression

Probabilistic existence of left-regular unbalanced bipartite expanders with expansion factor
strictly exceeding $(5 / 6) d$ on subsets of size up to $3 k$, together with zero-error
sparse-vector compression via Hall's Marriage Theorem and majority-vote decoding
(Buhrman, Miltersen, Radhakrishnan, and Venkatesh, 2002).

## Main definitions

- `PaperLib.InformationTheory.bipartiteNeighborhood`: right neighborhood of a left subset in a
  left-regular bipartite graph.
- `PaperLib.InformationTheory.bitWidth`, `PaperLib.InformationTheory.natToBoolVec`,
  `PaperLib.InformationTheory.boolVecToNat`, `PaperLib.InformationTheory.finToBits`,
  `PaperLib.InformationTheory.bitsToFin`, `PaperLib.InformationTheory.symToBits`,
  `PaperLib.InformationTheory.bitsToSym`: fixed-width binary encoding helpers.

## Main results

- `PaperLib.InformationTheory.bipartiteNeighborhood_def`,
  `PaperLib.InformationTheory.mem_bipartiteNeighborhood`,
  `PaperLib.InformationTheory.bipartiteNeighborhood_empty`,
  `PaperLib.InformationTheory.bipartiteNeighborhood_subset_of_subset`.
- `PaperLib.InformationTheory.exists_bipartite_expander`: existence of left-regular $(d, B)$
  bipartite expanders with $|N_f(U)| > 5 t |U|$ for $1 \le |U| \le 3 k$.
- `PaperLib.InformationTheory.one_le_bitWidth`, `PaperLib.InformationTheory.le_two_pow_bitWidth`,
  `PaperLib.InformationTheory.bitWidth_le`,
  `PaperLib.InformationTheory.boolVecToNat_natToBoolVec`,
  `PaperLib.InformationTheory.bitsToFin_finToBits`,
  `PaperLib.InformationTheory.bitsToSym_symToBits`.
- `PaperLib.InformationTheory.exists_sparse_vector_compressor`: zero-error locally decodable
  compression of $k$-sparse vectors in $\beta^m$ into $O(k \log(m / k) \log |\beta|)$ bits with
  $O(\log(m / k) \log |\beta|)$ bit probes per coordinate.

## References

- H. Buhrman, P. B. Miltersen, J. Radhakrishnan, and S. Venkatesh, *Are Bitvectors Optimal?*,
  SIAM Journal on Computing 31 (2002), 1723–1744, DOI `10.1137/s0097539702405292`.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press (2011), ISBN `978-0-521-19681-9`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience
  (2006), DOI `10.1002/047174882x`, ISBN `978-0-471-24195-9`.
* Shashank Vatedka, Venkat Chandar, Aslan Tchamkerten, *Local Decoding in Distributed
  Compression*, arXiv:2204.07518 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Unbalanced bipartite expanders via probabilistic counting -/

section BipartiteExpander

/-- Right neighborhood $N_f(U) = \{(r, f(r, i)) : r \in \mathrm{Fin}\, d,\; i \in U\}$ of a left
subset $U \subseteq \mathrm{Fin}\, m$ in `f : Fin d → Fin m → Fin B`. -/
def bipartiteNeighborhood {d m B : ℕ} (f : Fin d → Fin m → Fin B) (U : Finset (Fin m)) :
    Finset (Fin d × Fin B) := by
  classical exact Finset.univ.biUnion (fun r ↦ U.image (fun i ↦ (r, f r i)))

/-- Definitional unfolding of `bipartiteNeighborhood`. -/
lemma bipartiteNeighborhood_def {d m B : ℕ} (f : Fin d → Fin m → Fin B)
    (U : Finset (Fin m)) :
    bipartiteNeighborhood f U =
      by
        classical
        exact Finset.univ.biUnion (fun r ↦ U.image (fun i ↦ (r, f r i))) := by
  rfl

/-- Membership characterization for `bipartiteNeighborhood`. -/
@[simp, grind =] lemma mem_bipartiteNeighborhood {d m B : ℕ} (f : Fin d → Fin m → Fin B)
    (U : Finset (Fin m)) (p : Fin d × Fin B) :
    p ∈ bipartiteNeighborhood f U ↔ ∃ i ∈ U, f p.1 i = p.2 := by
  classical
  simp only [bipartiteNeighborhood, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨r, i, hi, hp⟩
    rcases p with ⟨r', b'⟩
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp hp
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, hfi⟩
    exact ⟨p.1, i, hi, Prod.ext rfl hfi⟩

/-- The bipartite neighborhood of the empty set is empty. -/
@[simp] lemma bipartiteNeighborhood_empty {d m B : ℕ} (f : Fin d → Fin m → Fin B) :
    bipartiteNeighborhood f ∅ = ∅ := by
  ext p; simp

/-- Monotonicity of `bipartiteNeighborhood` in the left subset `U`. -/
lemma bipartiteNeighborhood_subset_of_subset {d m B : ℕ} (f : Fin d → Fin m → Fin B)
    {U V : Finset (Fin m)} (hUV : U ⊆ V) :
    bipartiteNeighborhood f U ⊆ bipartiteNeighborhood f V := by
  intro p hp
  obtain ⟨i, hi, hfi⟩ := (mem_bipartiteNeighborhood f U p).mp hp
  exact (mem_bipartiteNeighborhood f V p).mpr ⟨i, hUV hi, hfi⟩

private lemma choose_mul_factorial_le_pow (n r : ℕ) :
    Nat.choose n r * r.factorial ≤ n ^ r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => simp
    | succ m =>
      calc
        Nat.choose (m + 1) (r + 1) * (r + 1).factorial
          = (Nat.choose (m + 1) (r + 1) * (r + 1)) * r.factorial := by
              rw [Nat.factorial_succ]; ring
        _ = (m + 1) * (Nat.choose m r * r.factorial) := by
              rw [← Nat.add_one_mul_choose_eq]; ring
        _ ≤ (m + 1) * m ^ r := Nat.mul_le_mul_left (m + 1) (ih m)
        _ ≤ (m + 1) * (m + 1) ^ r :=
              Nat.mul_le_mul_left (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) r)
        _ = (m + 1) ^ (r + 1) := by ring

private lemma pow_le_three_pow_mul_factorial (r : ℕ) :
    (r : ℝ) ^ r ≤ (3 : ℝ) ^ r * (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · norm_num
    · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
      have h1r_nn : (0 : ℝ) ≤ 1 + 1 / (r : ℝ) := by positivity
      have hexp1 : (1 + 1 / (r : ℝ)) ^ r ≤ Real.exp 1 := by
        calc
          (1 + 1 / (r : ℝ)) ^ r ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
            pow_le_pow_left₀ h1r_nn (by linarith [Real.add_one_le_exp (1 / (r : ℝ))]) r
          _ = Real.exp ((r : ℝ) * (1 / (r : ℝ))) := by rw [← Real.exp_natCast_mul]
          _ = Real.exp 1 := by rw [mul_one_div_cancel hr_pos.ne']
      have hexp_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hdiv : ((r + 1 : ℕ) : ℝ) / (r : ℝ) = 1 + 1 / (r : ℝ) := by
        push_cast; field_simp [hr_pos.ne']
      have hpow_div : (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r ≤ 3 :=
        hdiv ▸ hexp1.trans hexp_le3
      rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)] at hpow_div
      calc
        ((r + 1 : ℕ) : ℝ) ^ (r + 1) = ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ r := pow_succ' _ r
        _ ≤ ((r + 1 : ℕ) : ℝ) * (3 * (r : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hpow_div (Nat.cast_nonneg _)
        _ ≤ 3 * ((r + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ r * (r.factorial : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left ih
              (show (0 : ℝ) ≤ 3 * ((r + 1 : ℕ) : ℝ) by positivity)
            linarith
        _ = (3 : ℝ) ^ (r + 1) * (((r + 1).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring

private lemma choose_cast_le_three_mul_div_pow (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (Nat.choose n r : ℝ) ≤ (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h1 : (Nat.choose n r : ℝ) * (r : ℝ) ^ r ≤ (3 * (n : ℝ)) ^ r := by
    calc
      (Nat.choose n r : ℝ) * (r : ℝ) ^ r
        ≤ (Nat.choose n r : ℝ) * ((3 : ℝ) ^ r * (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (pow_le_three_pow_mul_factorial r) (Nat.cast_nonneg _)
      _ = (3 : ℝ) ^ r * ((Nat.choose n r * r.factorial : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (3 : ℝ) ^ r * ((n ^ r : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast choose_mul_factorial_le_pow n r)
            (by positivity)
      _ = (3 * (n : ℝ)) ^ r := by push_cast; ring
  rw [div_pow, le_div_iff₀ (pow_pos hr_pos r)]
  exact h1

private lemma prod_natCast_le_sum_div_pow {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℕ) :
    (∏ r : Fin d, (c r : ℝ)) ≤ ((∑ r : Fin d, (c r : ℝ)) / (d : ℝ)) ^ d := by
  let S : ℝ := ∑ r : Fin d, (c r : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hc0 : ∀ r : Fin d, c r = 0 := fun r ↦ by
      have hle := Finset.single_le_sum (f := fun r : Fin d ↦ (c r : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ r)
      have hcr0 : (c r : ℝ) = 0 := le_antisymm (hle.trans hS0.symm.le) (Nat.cast_nonneg _)
      exact Nat.cast_eq_zero.mp hcr0
    obtain ⟨r₀⟩ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hc0 r₀])]
    dsimp only [S] at hS0
    rw [← hS0, zero_div, zero_pow (by omega)]
  · let μ : ℝ := S / (d : ℝ)
    have hμ_pos : 0 < μ := div_pos hS_pos hd_pos
    have hprod_le : (∏ r : Fin d, ((c r : ℝ) / μ)) ≤ 1 := by
      calc
        (∏ r : Fin d, ((c r : ℝ) / μ))
          ≤ ∏ r : Fin d, Real.exp ((c r : ℝ) / μ - 1) :=
            Finset.prod_le_prod₀
              (fun r _ ↦ div_nonneg (Nat.cast_nonneg (c r)) hμ_pos.le)
              (fun r _ ↦ by linarith [Real.add_one_le_exp ((c r : ℝ) / μ - 1)])
        _ = Real.exp (∑ r : Fin d, ((c r : ℝ) / μ - 1)) := (Real.exp_sum _ _).symm
        _ = Real.exp 0 := by
            congr 1
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            change S * (S / (d : ℝ))⁻¹ - (d : ℝ) = 0
            field_simp [hS_pos.ne', hd_pos.ne']
            ring
        _ = 1 := Real.exp_zero
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_le_one (pow_pos hμ_pos d)] at hprod_le
    exact hprod_le

private lemma card_restrict_eq_fiber_sum {d B : ℕ} (T : Finset (Fin d × Fin B)) :
    ∑ r : Fin d, ((T.filter (fun p ↦ p.1 = r)).image Prod.snd).card = T.card := by
  classical
  have hfiber : ∀ r : Fin d,
      ((T.filter (fun p ↦ p.1 = r)).image Prod.snd).card = (T.filter (fun p ↦ p.1 = r)).card :=
    fun r ↦ Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq ↦ by
      have h1 : p₁.1 = r := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = r := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) hEq
  simp_rw [hfiber]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma card_bad_functions_le {d m B s c : ℕ} (hd : 1 ≤ d)
    {U : Finset (Fin m)} (hU : U.card = s) {T : Finset (Fin d × Fin B)} (hT : T.card = c) :
    ((Finset.univ.filter
      (fun f : Fin d → Fin m → Fin B ↦ bipartiteNeighborhood f U ⊆ T)).card : ℝ) ≤
      ((c : ℝ) / (d : ℝ)) ^ (d * s) * (B : ℝ) ^ (d * (m - s)) := by
  classical
  let Sr : Fin d → Finset (Fin B) := fun r ↦ (T.filter (fun p ↦ p.1 = r)).image Prod.snd
  let Gr : Fin d → Finset (Fin m → Fin B) :=
    fun r ↦ Finset.univ.filter (fun g : Fin m → Fin B ↦ ∀ i ∈ U, g i ∈ Sr r)
  have hsub : (Finset.univ.filter
      (fun f : Fin d → Fin m → Fin B ↦ bipartiteNeighborhood f U ⊆ T)) ⊆
      Fintype.piFinset Gr := by
    intro f hf
    rw [Fintype.mem_piFinset]
    intro r
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
    have hmemT : (r, f r i) ∈ T :=
      (Finset.mem_filter.mp hf).2 ((mem_bipartiteNeighborhood f U (r, f r i)).mpr ⟨i, hi, rfl⟩)
    exact Finset.mem_image.mpr ⟨(r, f r i), Finset.mem_filter.mpr ⟨hmemT, rfl⟩, rfl⟩
  have hGr_card : ∀ r : Fin d, (Gr r).card ≤ (Sr r).card ^ s * B ^ (m - s) := by
    intro r
    let φ : ↥(Gr r) → (↥U → ↥(Sr r)) × (↥(Uᶜ) → Fin B) :=
      fun g ↦ (fun i ↦ ⟨g.val i.val, (Finset.mem_filter.mp g.property).2 i.val i.property⟩,
        fun j ↦ g.val j.val)
    have hφ_inj : Function.Injective φ := by
      intro g₁ g₂ hEq
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ U
      · exact congrArg Subtype.val (congrFun (congrArg Prod.fst hEq) ⟨x, hx⟩)
      · exact congrFun (congrArg Prod.snd hEq) ⟨x, Finset.mem_compl.mpr hx⟩
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin,
      Finset.card_compl, Fintype.card_fin, hU] at hcard
    exact hcard
  have hcard_nat :
      (Finset.univ.filter
        (fun f : Fin d → Fin m → Fin B ↦ bipartiteNeighborhood f U ⊆ T)).card ≤
        (∏ r : Fin d, (Sr r).card) ^ s * B ^ (d * (m - s)) := by
    calc
      (Finset.univ.filter
        (fun f : Fin d → Fin m → Fin B ↦ bipartiteNeighborhood f U ⊆ T)).card
        ≤ (Fintype.piFinset Gr).card := Finset.card_le_card hsub
      _ = ∏ r : Fin d, (Gr r).card := Fintype.card_piFinset Gr
      _ ≤ ∏ r : Fin d, ((Sr r).card ^ s * B ^ (m - s)) :=
          Finset.prod_le_prod (fun r _ ↦ hGr_card r)
      _ = (∏ r : Fin d, (Sr r).card ^ s) * (∏ _r : Fin d, B ^ (m - s)) :=
          Finset.prod_mul_distrib
      _ = (∏ r : Fin d, (Sr r).card) ^ s * B ^ (d * (m - s)) := by
          rw [Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul']
  have hsum_Sr : ∑ r : Fin d, ((Sr r).card : ℝ) = (c : ℝ) := by
    have hnat := card_restrict_eq_fiber_sum T
    rw [hT] at hnat
    exact_mod_cast hnat
  have hamgm : (∏ r : Fin d, ((Sr r).card : ℝ)) ≤ ((c : ℝ) / (d : ℝ)) ^ d := by
    simpa [hsum_Sr] using prod_natCast_le_sum_div_pow hd (fun r ↦ (Sr r).card)
  have hamgm_pow :
      (∏ r : Fin d, ((Sr r).card : ℝ)) ^ s ≤ ((c : ℝ) / (d : ℝ)) ^ (d * s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hamgm s
  calc
    ((Finset.univ.filter
      (fun f : Fin d → Fin m → Fin B ↦ bipartiteNeighborhood f U ⊆ T)).card : ℝ)
      ≤ ((∏ r : Fin d, (Sr r).card) ^ s * B ^ (d * (m - s)) : ℕ) := by exact_mod_cast hcard_nat
    _ = (∏ r : Fin d, ((Sr r).card : ℝ)) ^ s * (B : ℝ) ^ (d * (m - s)) := by push_cast; rfl
    _ ≤ ((c : ℝ) / (d : ℝ)) ^ (d * s) * (B : ℝ) ^ (d * (m - s)) :=
        mul_le_mul_of_nonneg_right hamgm_pow (by positivity)

private lemma geom_sum_one_sixteenth_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 16 : ℝ) ^ j ≤ 16 / 15 := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp only [pow_succ', ← Finset.mul_sum]
    linarith

private lemma three_mul_lt_mul_two_pow_clog {m k : ℕ} (hk : 1 ≤ k) (hkm : 3 * k ≤ m) :
    3 * m < k * 2 ^ Nat.clog 2 (4 * m / k) := by
  have h12 : 12 ≤ 4 * m / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hlt : 4 * m < k * (4 * m / k + 1) := Nat.lt_mul_div_succ (4 * m) hk
  have hmul : 12 * m < 4 * (k * (4 * m / k)) := by
    calc
      12 * m < 3 * (k * (4 * m / k + 1)) := by omega
      _ = k * (3 * (4 * m / k + 1)) := by ring
      _ ≤ k * (4 * (4 * m / k)) := Nat.mul_le_mul_left k (by omega)
      _ = 4 * (k * (4 * m / k)) := by ring
  have hdiv : 3 * m < k * (4 * m / k) := by omega
  exact hdiv.trans_le (Nat.mul_le_mul_left k (Nat.le_pow_clog (by norm_num) (4 * m / k)))

private lemma single_size_term_le {m k s : ℕ} (hk : 1 ≤ k) (hkm : 3 * k ≤ m)
    (hs1 : 1 ≤ s) (hsk : s ≤ 3 * k) :
    let t := Nat.clog 2 (4 * m / k) + 2
    let d := 6 * t
    let B := 2500 * k
    (Nat.choose m s : ℝ) * (Nat.choose (d * B) (5 * t * s) : ℝ) *
      (((5 * t * s : ℝ) / ((d * B : ℕ) : ℝ)) ^ (d * s)) ≤ (1 / 16 : ℝ) ^ s := by
  intro t d B
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have ht2 : 2 ≤ t := Nat.le_add_left 2 _
  have ht_pos : (0 : ℝ) < t := by positivity
  have h5ts_pos : 1 ≤ 5 * t * s := by nlinarith
  have hd_eq : (d : ℝ) = 6 * (t : ℝ) := by simp [d]
  have hB_eq : (B : ℝ) = 2500 * (k : ℝ) := by simp [B]
  have hdB_pos : (0 : ℝ) < ((d * B : ℕ) : ℝ) := by positivity
  have h5ts_real_pos : (0 : ℝ) < (5 * t * s : ℝ) := by positivity
  let X : ℝ := (5 * t * s : ℝ) / ((d * B : ℕ) : ℝ)
  have hX_pos : 0 < X := div_pos h5ts_real_pos hdB_pos
  have hch_m : (Nat.choose m s : ℝ) ≤ (3 * (m : ℝ) / (s : ℝ)) ^ s :=
    choose_cast_le_three_mul_div_pow m hs1
  have hch_dB : (Nat.choose (d * B) (5 * t * s) : ℝ) ≤
      (3 * ((d * B : ℕ) : ℝ) / (5 * t * s : ℝ)) ^ (5 * t * s) := by
    simpa [Nat.cast_mul, mul_assoc] using choose_cast_le_three_mul_div_pow (d * B) h5ts_pos
  have hinv : 3 * ((d * B : ℕ) : ℝ) / (5 * t * s : ℝ) = 3 * X⁻¹ := by
    simp only [X, inv_div]; ring
  have hds_split : d * s = 5 * t * s + t * s := by simp [d]; ring
  have hpart2 :
      (3 * ((d * B : ℕ) : ℝ) / (5 * t * s : ℝ)) ^ (5 * t * s) * X ^ (d * s) ≤
        ((1 / 10 : ℝ) * ((s : ℝ) / (k : ℝ))) ^ (t * s) := by
    rw [hinv, hds_split, pow_add, mul_pow, mul_assoc,
      ← mul_assoc (X⁻¹ ^ (5 * t * s)), ← mul_pow, inv_mul_cancel₀ hX_pos.ne', one_pow, one_mul,
      show 5 * t * s = 5 * (t * s) by ring, pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ (t * s)
    have hX_simp : (3 : ℝ) ^ 5 * X = 1215 * (s : ℝ) / (15000 * (k : ℝ)) := by
      simp only [X]; push_cast; rw [hd_eq, hB_eq]; field_simp [ht_pos.ne', hk_pos.ne']; ring
    rw [hX_simp]
    calc
      1215 * (s : ℝ) / (15000 * (k : ℝ))
        ≤ 1500 * (s : ℝ) / (15000 * (k : ℝ)) := by gcongr; norm_num
      _ = (1 / 10 : ℝ) * ((s : ℝ) / (k : ℝ)) := by ring
  have hts_split : t * s = s + (t - 1) * s := by
    have : t = 1 + (t - 1) := by omega
    calc
      t * s = (1 + (t - 1)) * s := by rw [← this]
      _ = s + (t - 1) * s := by ring
  have hsk_le3 : (s : ℝ) / (k : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hk_pos]
    exact_mod_cast hsk
  have hclog_bound : (1 / 2 : ℝ) ^ (t - 1) ≤ (k : ℝ) / (6 * (m : ℝ)) := by
    have hnat := three_mul_lt_mul_two_pow_clog hk hkm
    have hreal : 6 * (m : ℝ) < (k : ℝ) * (2 * (2 : ℝ) ^ Nat.clog 2 (4 * m / k)) := by
      have h2 : 6 * m < k * (2 * 2 ^ Nat.clog 2 (4 * m / k)) := by linarith
      exact_mod_cast h2
    have ht1 : t - 1 = Nat.clog 2 (4 * m / k) + 1 := by simp [t]
    rw [ht1, pow_succ', one_div_pow,
      show (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ Nat.clog 2 (4 * m / k)) =
        1 / (2 * (2 : ℝ) ^ Nat.clog 2 (4 * m / k)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpart3 :
      (3 * (m : ℝ) / (s : ℝ)) ^ s * ((1 / 10 : ℝ) * ((s : ℝ) / (k : ℝ))) ^ (t * s) ≤
        (1 / 16 : ℝ) ^ s := by
    rw [hts_split, pow_add, pow_mul, ← mul_assoc, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ s
    have hcancel : (3 * (m : ℝ) / (s : ℝ)) * ((1 / 10 : ℝ) * ((s : ℝ) / (k : ℝ))) =
        (3 * (m : ℝ) / (k : ℝ)) * (1 / 10 : ℝ) := by
      field_simp [hs_pos.ne', hk_pos.ne']
    rw [hcancel]
    have h310 : ((1 / 10 : ℝ) * ((s : ℝ) / (k : ℝ))) ^ (t - 1) ≤ (1 / 2 : ℝ) ^ (t - 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ (t - 1)
      linarith
    calc
      (3 * (m : ℝ) / (k : ℝ)) * (1 / 10 : ℝ) * ((1 / 10 : ℝ) * ((s : ℝ) / (k : ℝ))) ^ (t - 1)
        ≤ (3 * (m : ℝ) / (k : ℝ)) * (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (t - 1) :=
          mul_le_mul_of_nonneg_left h310 (by positivity)
      _ ≤ (3 * (m : ℝ) / (k : ℝ)) * (1 / 10 : ℝ) * ((k : ℝ) / (6 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hclog_bound (by positivity)
      _ = 1 / 20 := by field_simp [hm_pos.ne', hk_pos.ne']; ring
      _ ≤ 1 / 16 := by norm_num
  calc
    (Nat.choose m s : ℝ) * (Nat.choose (d * B) (5 * t * s) : ℝ) * X ^ (d * s)
      = (Nat.choose m s : ℝ) *
          ((Nat.choose (d * B) (5 * t * s) : ℝ) * X ^ (d * s)) := mul_assoc _ _ _
    _ ≤ (3 * (m : ℝ) / (s : ℝ)) ^ s *
          ((3 * ((d * B : ℕ) : ℝ) / (5 * t * s : ℝ)) ^ (5 * t * s) * X ^ (d * s)) :=
          mul_le_mul hch_m (mul_le_mul_of_nonneg_right hch_dB (by positivity))
            (by positivity) (by positivity)
    _ ≤ (3 * (m : ℝ) / (s : ℝ)) ^ s * ((1 / 10 : ℝ) * ((s : ℝ) / (k : ℝ))) ^ (t * s) :=
        mul_le_mul_of_nonneg_left hpart2 (by positivity)
    _ ≤ (1 / 16 : ℝ) ^ s := hpart3

/-- **Unbalanced bipartite expander existence** (Buhrman–Miltersen–Radhakrishnan–Venkatesh 2002):
for `1 ≤ k` and `3 * k ≤ m`, letting `t = Nat.clog 2 (4 * m / k) + 2`, `d = 6 * t`, and
`B = 2500 * k`, there exists a family `f : Fin d → Fin m → Fin B` such that every left subset
`U : Finset (Fin m)` with `1 ≤ U.card` and `U.card ≤ 3 * k` has right neighborhood strictly
larger than `5 * t * U.card`. -/
theorem exists_bipartite_expander {m k : ℕ} (hk : 1 ≤ k) (hkm : 3 * k ≤ m) :
    ∃ f : Fin (6 * (Nat.clog 2 (4 * m / k) + 2)) → Fin m → Fin (2500 * k),
      ∀ U : Finset (Fin m), 1 ≤ U.card → U.card ≤ 3 * k →
        5 * (Nat.clog 2 (4 * m / k) + 2) * U.card < (bipartiteNeighborhood f U).card := by
  classical
  let t := Nat.clog 2 (4 * m / k) + 2
  let d := 6 * t
  let B := 2500 * k
  change ∃ f : Fin d → Fin m → Fin B,
    ∀ U : Finset (Fin m), 1 ≤ U.card → U.card ≤ 3 * k →
      5 * t * U.card < (bipartiteNeighborhood f U).card
  by_contra hno
  push Not at hno
  have hd1 : 1 ≤ d := by simp [d, t]; omega
  let Bad : Finset (Fin m) → Finset (Fin d × Fin B) → Finset (Fin d → Fin m → Fin B) :=
    fun U T ↦ Finset.univ.filter (fun f ↦ bipartiteNeighborhood f U ⊆ T)
  have huniv_sub : (Finset.univ : Finset (Fin d → Fin m → Fin B)) ⊆
      (Finset.Icc 1 (3 * k)).biUnion (fun s ↦
        (Finset.powersetCard s (Finset.univ : Finset (Fin m))).biUnion (fun U ↦
          (Finset.powersetCard (5 * t * s) (Finset.univ : Finset (Fin d × Fin B))).biUnion
            (fun T ↦ Bad U T))) := by
    intro f _
    obtain ⟨U, hU1, hU3, hNU⟩ := hno f
    have hcard_le : 5 * t * U.card ≤ Fintype.card (Fin d × Fin B) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      calc
        5 * t * U.card ≤ 5 * t * (3 * k) := Nat.mul_le_mul_left (5 * t) hU3
        _ ≤ (6 * t) * (2500 * k) := by nlinarith
    obtain ⟨T, hUT, hTcard⟩ := Finset.exists_superset_card_eq hNU hcard_le
    rw [Finset.mem_biUnion]
    refine ⟨U.card, Finset.mem_Icc.mpr ⟨hU1, hU3⟩, Finset.mem_biUnion.mpr ?_⟩
    refine ⟨U, Finset.mem_powersetCard_univ.mpr rfl, Finset.mem_biUnion.mpr ?_⟩
    exact ⟨T, Finset.mem_powersetCard_univ.mpr hTcard,
      Finset.mem_filter.mpr ⟨Finset.mem_univ f, hUT⟩⟩
  have hcard_univ : Fintype.card (Fin d → Fin m → Fin B) = B ^ (d * m) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul']
  have hsum_nat : B ^ (d * m) ≤
      ∑ s ∈ Finset.Icc 1 (3 * k),
        ∑ U ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
          ∑ T ∈ Finset.powersetCard (5 * t * s) (Finset.univ : Finset (Fin d × Fin B)),
            (Bad U T).card := by
    rw [← hcard_univ, ← Finset.card_univ]
    refine (Finset.card_le_card huniv_sub).trans ?_
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun U _ ↦ ?_)
    exact Finset.card_biUnion_le
  have hsum_real : ((B ^ (d * m) : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 (3 * k),
        (Nat.choose m s : ℝ) * (Nat.choose (d * B) (5 * t * s) : ℝ) *
          (((5 * t * s : ℝ) / (d : ℝ)) ^ (d * s) * (B : ℝ) ^ (d * (m - s))) := by
    have hcast : ((B ^ (d * m) : ℕ) : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 (3 * k),
          ∑ U ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
            ∑ T ∈ Finset.powersetCard (5 * t * s) (Finset.univ : Finset (Fin d × Fin B)),
              ((Bad U T).card : ℝ) := by exact_mod_cast hsum_nat
    refine hcast.trans (Finset.sum_le_sum fun s hs ↦ ?_)
    have hinner :
        (∑ U ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
          ∑ T ∈ Finset.powersetCard (5 * t * s) (Finset.univ : Finset (Fin d × Fin B)),
            ((Bad U T).card : ℝ)) ≤
        ∑ _U ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
          ∑ _T ∈ Finset.powersetCard (5 * t * s) (Finset.univ : Finset (Fin d × Fin B)),
            (((5 * t * s : ℝ) / (d : ℝ)) ^ (d * s) * (B : ℝ) ^ (d * (m - s))) := by
      refine Finset.sum_le_sum fun U hU ↦ Finset.sum_le_sum fun T hT ↦ ?_
      have hU' : U.card = s := Finset.mem_powersetCard_univ.mp hU
      have hT' : T.card = 5 * t * s := Finset.mem_powersetCard_univ.mp hT
      have hbad := card_bad_functions_le (B := B) hd1 hU' hT'
      simpa [Nat.cast_mul] using hbad
    refine hinner.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, nsmul_eq_mul]
    ring
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by positivity)
  have hB_pow_pos : (0 : ℝ) < (B : ℝ) ^ (d * m) := pow_pos hB_pos (d * m)
  have hdiv_le : (1 : ℝ) ≤ ∑ s ∈ Finset.Icc 1 (3 * k), (1 / 16 : ℝ) ^ s := by
    have h1 := div_le_div_of_nonneg_right hsum_real hB_pow_pos.le
    rw [Nat.cast_pow, div_self hB_pow_pos.ne', div_eq_mul_inv, Finset.sum_mul] at h1
    refine h1.trans (Finset.sum_le_sum fun s hs ↦ ?_)
    rw [← div_eq_mul_inv]
    obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
    have hs_le : s ≤ m := hsk.trans (by omega)
    have hdm : d * m = d * s + d * (m - s) := by
      have : m = s + (m - s) := (Nat.add_sub_of_le hs_le).symm
      calc
        d * m = d * (s + (m - s)) := by rw [← this]
        _ = d * s + d * (m - s) := Nat.mul_add d s (m - s)
    have hsplit_pow : (((5 * t * s : ℝ) / (d : ℝ)) ^ (d * s) * (B : ℝ) ^ (d * (m - s))) /
        (B : ℝ) ^ (d * m) = ((5 * t * s : ℝ) / ((d * B : ℕ) : ℝ)) ^ (d * s) := by
      rw [hdm, pow_add, mul_div_mul_right _ _ (pow_pos hB_pos _).ne', ← div_pow, div_div,
        show (d : ℝ) * (B : ℝ) = ((d * B : ℕ) : ℝ) by push_cast; rfl]
    rw [mul_div_assoc, hsplit_pow]
    exact single_size_term_le hk hkm hs1 hsk
  have hsum_lt_one : ∑ s ∈ Finset.Icc 1 (3 * k), (1 / 16 : ℝ) ^ s ≤ 1 / 15 := by
    have hIcc : Finset.Icc 1 (3 * k) =
        (Finset.range (3 * k)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hs1, hsk⟩; exact ⟨s - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum]
    linarith [geom_sum_one_sixteenth_le (3 * k)]
  linarith

end BipartiteExpander

/-! ### Bit-packing and Hall's Marriage Theorem sparse-vector compressor -/

section SparseVectorCompressor

/-- Binary bit-width $\max(1, \lceil \log_2 n \rceil)$ sufficient to represent `Fin n`. -/
def bitWidth (n : ℕ) : ℕ := max 1 (Nat.clog 2 n)

/-- Every `bitWidth n` is at least `1`. -/
lemma one_le_bitWidth (n : ℕ) : 1 ≤ bitWidth n := by
  exact le_max_left 1 _

/-- Every natural number `n` satisfies `n ≤ 2 ^ bitWidth n`. -/
lemma le_two_pow_bitWidth (n : ℕ) : n ≤ 2 ^ bitWidth n := by
  rcases le_or_gt n 1 with hn | hn
  · exact hn.trans ((by norm_num : 1 ≤ 2).trans
      (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp (one_le_bitWidth n)) 2))
  · exact (Nat.le_pow_clog (by norm_num) n).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))

/-- Upper bound on `bitWidth n` from `1 ≤ L` and `n ≤ 2 ^ L`. -/
lemma bitWidth_le {n L : ℕ} (h1 : 1 ≤ L) (hL : n ≤ 2 ^ L) : bitWidth n ≤ L := by
  exact max_le h1 (Nat.clog_le_of_le_pow hL)

/-- Least-significant-bit-first `L`-bit binary expansion of a natural number `n`. -/
def natToBoolVec : (L : ℕ) → ℕ → (Fin L → Bool)
  | 0, _ => Fin.elim0
  | L + 1, n => Fin.cons (n % 2 == 1) (natToBoolVec L (n / 2))

/-- Value in `ℕ` of a least-significant-bit-first `L`-bit vector `v`. -/
def boolVecToNat : (L : ℕ) → (Fin L → Bool) → ℕ
  | 0, _ => 0
  | L + 1, v => (if v 0 then 1 else 0) + 2 * boolVecToNat L (Fin.tail v)

/-- Round-trip evaluation of `boolVecToNat` on `natToBoolVec`:
`boolVecToNat L (natToBoolVec L n) = n % 2 ^ L`. -/
@[simp] lemma boolVecToNat_natToBoolVec (L n : ℕ) :
    boolVecToNat L (natToBoolVec L n) = n % 2 ^ L := by
  induction L generalizing n with
  | zero => simp [boolVecToNat, Nat.mod_one]
  | succ L ih =>
    simp only [boolVecToNat, natToBoolVec, Fin.cons_zero, Fin.tail_cons, ih]
    set P := 2 ^ L
    have hP_pos : 0 < P := pow_pos (by norm_num) L
    have hmod2 : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    have hdiv2 : n / 2 = P * (n / 2 / P) + (n / 2) % P := (Nat.div_add_mod (n / 2) P).symm
    have hlt : (n / 2) % P < P := Nat.mod_lt _ hP_pos
    have hb0 : (if (n % 2 == 1) then 1 else 0) = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [hb0]
    have hn_eq : n = (P * 2) * (n / 2 / P) + (n % 2 + 2 * ((n / 2) % P)) := by
      calc
        n = 2 * (n / 2) + n % 2 := hdiv
        _ = 2 * (P * (n / 2 / P) + (n / 2) % P) + n % 2 := by nth_rw 1 [hdiv2]
        _ = (P * 2) * (n / 2 / P) + (n % 2 + 2 * ((n / 2) % P)) := by ring
    have hrem_lt : n % 2 + 2 * ((n / 2) % P) < P * 2 := by omega
    have hpow : 2 ^ (L + 1) = P * 2 := pow_succ 2 L
    have hrhs : n % 2 ^ (L + 1) = n % 2 + 2 * ((n / 2) % P) := by
      nth_rw 1 [hn_eq, hpow]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    exact hrhs.symm

/-- Fixed-width `L`-bit binary encoding of `x : Fin N`. -/
def finToBits (L : ℕ) {N : ℕ} (x : Fin N) : Fin L → Bool := natToBoolVec L x.val

/-- Fixed-width `L`-bit binary decoding into `Fin N` (for `0 < N`). -/
def bitsToFin (L : ℕ) {N : ℕ} (hN : 0 < N) (v : Fin L → Bool) : Fin N :=
  ⟨boolVecToNat L v % N, Nat.mod_lt _ hN⟩

/-- Left-inverse property of `bitsToFin` on `finToBits` when `N ≤ 2 ^ L`. -/
@[simp] lemma bitsToFin_finToBits (L : ℕ) {N : ℕ} (hN : 0 < N) (hNL : N ≤ 2 ^ L)
    (x : Fin N) :
    bitsToFin L hN (finToBits L x) = x := by
  ext
  simp only [bitsToFin, finToBits, boolVecToNat_natToBoolVec]
  rw [Nat.mod_eq_of_lt (x.isLt.trans_le hNL), Nat.mod_eq_of_lt x.isLt]

/-- Fixed-width `L`-bit binary encoding of elements of a finite type `α`. -/
def symToBits {α : Type*} [Fintype α] (L : ℕ) (a : α) : Fin L → Bool :=
  finToBits L (Fintype.equivFin α a)

/-- Fixed-width `L`-bit binary decoding into a finite nonempty type `α`. -/
def bitsToSym {α : Type*} [Fintype α] [Nonempty α] (L : ℕ) (v : Fin L → Bool) : α :=
  (Fintype.equivFin α).symm (bitsToFin L Fintype.card_pos v)

/-- Left-inverse property of `bitsToSym` on `symToBits` when `Fintype.card α ≤ 2 ^ L`. -/
@[simp] lemma bitsToSym_symToBits {α : Type*} [Fintype α] [Nonempty α] {L : ℕ}
    (hL : Fintype.card α ≤ 2 ^ L) (a : α) :
    bitsToSym L (symToBits L a) = a := by
  simp only [bitsToSym, symToBits, bitsToFin_finToBits L Fintype.card_pos hL,
    Equiv.symm_apply_apply]

private def heavyLeftVertices {m k t : ℕ} (f : Fin (6 * t) → Fin m → Fin (2500 * k))
    (U : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i ↦
    i ∉ U ∧
    2 * t ≤
      (Finset.univ.filter (fun r : Fin (6 * t) ↦ (r, f r i) ∈ bipartiteNeighborhood f U)).card)

private def closureStep {m k t : ℕ} (f : Fin (6 * t) → Fin m → Fin (2500 * k))
    (U : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact if h : (heavyLeftVertices f U).Nonempty then
    insert ((heavyLeftVertices f U).min' h) U
  else U

private lemma subset_closureStep {m k t : ℕ} (f : Fin (6 * t) → Fin m → Fin (2500 * k))
    (U : Finset (Fin m)) : U ⊆ closureStep f U := by
  classical
  dsimp only [closureStep]
  split_ifs with h
  · exact Finset.subset_insert _ U
  · exact Finset.Subset.rfl

private lemma closureStep_cases {m k t : ℕ} (f : Fin (6 * t) → Fin m → Fin (2500 * k))
    (U : Finset (Fin m)) :
    (heavyLeftVertices f U = ∅ ∧ closureStep f U = U) ∨
    (∃ i ∉ U, closureStep f U = insert i U ∧
      (bipartiteNeighborhood f (insert i U)).card + 2 * t ≤
        (bipartiteNeighborhood f U).card + 6 * t) := by
  classical
  dsimp only [closureStep]
  split_ifs with h
  · right
    let i := (heavyLeftVertices f U).min' h
    have hi_mem : i ∈ heavyLeftVertices f U := Finset.min'_mem (heavyLeftVertices f U) h
    have hi_pair : i ∉ U ∧
        2 * t ≤ (Finset.univ.filter (fun r : Fin (6 * t) ↦
          (r, f r i) ∈ bipartiteNeighborhood f U)).card := by
      simpa [heavyLeftVertices] using hi_mem
    obtain ⟨hi_notMem, hi_deg⟩ := hi_pair
    refine ⟨i, hi_notMem, rfl, ?_⟩
    let Ni : Finset (Fin (6 * t) × Fin (2500 * k)) := Finset.univ.image (fun r ↦ (r, f r i))
    have hNi_card : Ni.card = 6 * t := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ hEq ↦ (Prod.mk.injEq _ _ _ _).mp hEq |>.1),
        Finset.card_univ, Fintype.card_fin]
    have hunion_eq : bipartiteNeighborhood f (insert i U) = bipartiteNeighborhood f U ∪ Ni := by
      ext ⟨r, b⟩
      simp only [mem_bipartiteNeighborhood, Finset.mem_insert, exists_eq_or_imp,
        Finset.mem_union, Ni, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact Or.inr ⟨r, rfl, rfl⟩
        · exact Or.inl ⟨j, hj, rfl⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨r', rfl, rfl⟩)
        · exact Or.inr ⟨j, hj, rfl⟩
        · exact Or.inl rfl
    have hinter_sub :
        (Finset.univ.filter (fun r : Fin (6 * t) ↦ (r, f r i) ∈ bipartiteNeighborhood f U)).image
          (fun r ↦ (r, f r i)) ⊆ bipartiteNeighborhood f U ∩ Ni := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2,
        Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
    have hinter_card : 2 * t ≤ (bipartiteNeighborhood f U ∩ Ni).card := by
      refine hi_deg.trans ((Finset.card_image_of_injective _
        (fun r₁ r₂ hEq ↦ (Prod.mk.injEq _ _ _ _).mp hEq |>.1)).symm.trans_le
        (Finset.card_le_card hinter_sub))
    have hcard_iu := Finset.card_union_add_card_inter (bipartiteNeighborhood f U) Ni
    rw [← hunion_eq, hNi_card] at hcard_iu
    omega
  · left
    exact ⟨Finset.not_nonempty_iff_eq_empty.mp h, rfl⟩

private lemma exists_closed_superset_and_matching {m k t : ℕ} (hk : 1 ≤ k)
    (ht : 2 ≤ t) (f : Fin (6 * t) → Fin m → Fin (2500 * k))
    (hf : ∀ U : Finset (Fin m), 1 ≤ U.card → U.card ≤ 3 * k →
      5 * t * U.card < (bipartiteNeighborhood f U).card)
    (S₀ : Finset (Fin m)) (hS₀ : S₀.card ≤ k) :
    ∃ (S : Finset (Fin m)) (φ : ↥S × Fin (4 * t) → Fin (6 * t) × Fin (2500 * k)),
      S₀ ⊆ S ∧ Function.Injective φ ∧
      (∀ p : ↥S × Fin (4 * t), φ p ∈ bipartiteNeighborhood f {p.1.val}) ∧
      ∀ i : Fin m, i ∉ S →
        (Finset.univ.filter (fun r : Fin (6 * t) ↦ (r, f r i) ∈ bipartiteNeighborhood f S)).card <
          2 * t := by
  classical
  have hiter : ∀ n : ℕ,
      (heavyLeftVertices f ((closureStep f)^[n] S₀) = ∅ ∧
        ((closureStep f)^[n] S₀).card ≤ S₀.card + n) ∨
      (((closureStep f)^[n] S₀).card = S₀.card + n ∧
        (bipartiteNeighborhood f ((closureStep f)^[n] S₀)).card ≤
          6 * t * S₀.card + 4 * t * n) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rcases (heavyLeftVertices f S₀).eq_empty_or_nonempty with hemp | hne
      · exact Or.inl ⟨hemp, le_rfl⟩
      · right
        refine ⟨rfl, ?_⟩
        let img := (S₀ ×ˢ (Finset.univ : Finset (Fin (6 * t)))).image (fun p ↦ (p.2, f p.2 p.1))
        have hsub : bipartiteNeighborhood f S₀ ⊆ img := by
          rintro ⟨r, b⟩ hp
          obtain ⟨i, hi, hfi⟩ := (mem_bipartiteNeighborhood f S₀ (r, b)).mp hp
          dsimp only at hfi; subst hfi
          exact Finset.mem_image.mpr ⟨(i, r), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
        calc
          (bipartiteNeighborhood f S₀).card ≤ img.card := Finset.card_le_card hsub
          _ ≤ (S₀ ×ˢ (Finset.univ : Finset (Fin (6 * t)))).card := Finset.card_image_le
          _ = 6 * t * S₀.card + 4 * t * 0 := by
              rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set U := (closureStep f)^[n] S₀
      rcases ih with ⟨hemp, hcard⟩ | ⟨hcard, hnbr⟩
      · have heq : closureStep f U = U := by
          dsimp only [closureStep]
          split_ifs with hne
          · rw [hemp] at hne; exact absurd hne Finset.not_nonempty_empty
          · rfl
        exact Or.inl ⟨by rw [heq]; exact hemp, by rw [heq]; exact hcard.trans (by omega)⟩
      · rcases closureStep_cases f U with ⟨hemp, heq⟩ | ⟨i, hi_not, heq, hnbr_step⟩
        · exact Or.inl ⟨by rw [heq]; exact hemp, by rw [heq, hcard]; omega⟩
        · right
          refine ⟨by rw [heq, Finset.card_insert_of_notMem hi_not, hcard]; ring, ?_⟩
          rw [heq]
          calc
            (bipartiteNeighborhood f (insert i U)).card
              ≤ (bipartiteNeighborhood f U).card + 4 * t := by omega
            _ ≤ 6 * t * S₀.card + 4 * t * n + 4 * t := by omega
            _ = 6 * t * S₀.card + 4 * t * (n + 1) := by ring
  let S : Finset (Fin m) := (closureStep f)^[k] S₀
  have hS_sub : S₀ ⊆ S := by
    have hiter_sub : ∀ n : ℕ, S₀ ⊆ (closureStep f)^[n] S₀ := fun n ↦ by
      induction n with
      | zero => exact Finset.Subset.rfl
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_closureStep f _)
    exact hiter_sub k
  have hheavy_empty : heavyLeftVertices f S = ∅ := by
    rcases hiter k with ⟨hemp, _⟩ | ⟨hcard, hnbr⟩
    · exact hemp
    · exfalso
      rcases Nat.eq_zero_or_pos S₀.card with h0 | hpos
      · have hS₀_emp : S₀ = ∅ := Finset.card_eq_zero.mp h0
        have hemp0 : heavyLeftVertices f ∅ = ∅ := by
          ext x
          simp only [heavyLeftVertices, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, not_false_eq_true, bipartiteNeighborhood_empty]
          simp; omega
        have hstep0 : closureStep f ∅ = ∅ := by
          dsimp only [closureStep]
          split_ifs with hne
          · rw [hemp0] at hne; exact absurd hne Finset.not_nonempty_empty
          · rfl
        have hSk_eq : S = ∅ := by
          have : ∀ n : ℕ, (closureStep f)^[n] ∅ = ∅ := fun n ↦ by
            induction n with
            | zero => rfl
            | succ n ih => rw [Function.iterate_succ_apply', ih, hstep0]
          dsimp only [S]; rw [hS₀_emp]; exact this k
        have hSk_card : S.card = 0 := by rw [hSk_eq, Finset.card_empty]
        dsimp only [S] at hSk_card; omega
      · have hS1 : 1 ≤ S.card := by dsimp only [S]; omega
        have hS3 : S.card ≤ 3 * k := by dsimp only [S]; omega
        have hexp := hf S hS1 hS3
        have ht_pos : 0 < t := by omega
        have : 5 * t * (S₀.card + k) < 6 * t * S₀.card + 4 * t * k := by
          calc
            5 * t * (S₀.card + k) = 5 * t * S.card := by dsimp only [S]; rw [hcard]
            _ < (bipartiteNeighborhood f S).card := hexp
            _ ≤ 6 * t * S₀.card + 4 * t * k := hnbr
        nlinarith
  have hS_card : S.card ≤ 3 * k := by
    dsimp only [S]
    rcases hiter k with ⟨_, hcard⟩ | ⟨hcard, _⟩ <;> omega
  let nbr : ↥S × Fin (4 * t) → Finset (Fin (6 * t) × Fin (2500 * k)) :=
    fun p ↦ bipartiteNeighborhood f {p.1.val}
  have hHall : ∀ W : Finset (↥S × Fin (4 * t)), W.card ≤ (W.biUnion nbr).card := by
    intro W
    let U : Finset (Fin m) := W.image (fun p ↦ p.1.val)
    have hW_sub : W ⊆ (W.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin (4 * t))) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
    have hU_eq : (W.image Prod.fst).card = U.card := by
      have : U = (W.image Prod.fst).image Subtype.val := by ext x; simp [U]
      rw [this, Finset.card_image_of_injective _ Subtype.val_injective]
    have hW_card : W.card ≤ 4 * t * U.card := by
      calc
        W.card ≤ ((W.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin (4 * t)))).card :=
          Finset.card_le_card hW_sub
        _ = (W.image Prod.fst).card * (4 * t) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = 4 * t * U.card := by rw [hU_eq]; ring
    have hbiU : W.biUnion nbr = bipartiteNeighborhood f U := by
      ext q
      simp only [Finset.mem_biUnion, nbr, mem_bipartiteNeighborhood, Finset.mem_singleton,
        exists_eq_left, U, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, hq⟩; exact ⟨p.1.val, ⟨p, hp, rfl⟩, hq⟩
      · rintro ⟨i, ⟨p, hp, rfl⟩, hq⟩; exact ⟨p, hp, hq⟩
    rw [hbiU]
    rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
    · have hW_emp : W = ∅ := by
        rw [← Finset.card_eq_zero]; rw [hU_emp, Finset.card_empty, mul_zero] at hW_card; omega
      simp [hW_emp]
    · have hU_sub : U ⊆ S := fun i hi ↦ by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi; exact p.1.property
      have hU1 : 1 ≤ U.card := Finset.card_pos.mpr hU_ne
      have hU3 : U.card ≤ 3 * k := (Finset.card_le_card hU_sub).trans hS_card
      calc
        W.card ≤ 4 * t * U.card := hW_card
        _ ≤ 5 * t * U.card := Nat.mul_le_mul_right U.card (by omega)
        _ ≤ (bipartiteNeighborhood f U).card := (hf U hU1 hU3).le
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hHall
  refine ⟨S, φ, hS_sub, hφ_inj, hφ_mem, fun i hi ↦ ?_⟩
  by_contra hge
  push Not at hge
  have hmem : i ∈ heavyLeftVertices f S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hge⟩
  rw [hheavy_empty] at hmem
  exact Finset.notMem_empty i hmem

private def majorityVote {d : ℕ} {β : Type*} [Nonempty β] [DecidableEq β]
    (thresh : ℕ) (g : Fin d → β) : β := by
  classical
  exact if h : ∃ σ : β, thresh < (Finset.univ.filter (fun r : Fin d ↦ g r = σ)).card then
    Classical.choose h
  else
    Classical.arbitrary β

private lemma majorityVote_eq_of_card_ge {d thresh : ℕ} {β : Type*} [Nonempty β] [DecidableEq β]
    (hd : d < 2 * thresh + 1) (g : Fin d → β) (σ₀ : β)
    (hσ₀ : thresh + 1 ≤ (Finset.univ.filter (fun r : Fin d ↦ g r = σ₀)).card) :
    majorityVote thresh g = σ₀ := by
  classical
  have hex : ∃ σ : β, thresh < (Finset.univ.filter (fun r : Fin d ↦ g r = σ)).card :=
    ⟨σ₀, by omega⟩
  have hmaj : majorityVote thresh g = Classical.choose hex := by
    dsimp only [majorityVote]
    split_ifs
    rfl
  rw [hmaj]
  set σ₁ := Classical.choose hex
  have hσ₁ : thresh < (Finset.univ.filter (fun r : Fin d ↦ g r = σ₁)).card :=
    Classical.choose_spec hex
  by_contra hne
  let A₀ := Finset.univ.filter (fun r : Fin d ↦ g r = σ₀)
  let A₁ := Finset.univ.filter (fun r : Fin d ↦ g r = σ₁)
  have hA₀ : thresh + 1 ≤ A₀.card := hσ₀
  have hA₁ : thresh < A₁.card := hσ₁
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun r hr₀ hr₁ ↦
    hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₀).2)
  have hunion : (A₀ ∪ A₁).card ≤ d := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (A₀ ∪ A₁)
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  omega

/-- **Zero-error sparse-vector compressor** (Buhrman–Miltersen–Radhakrishnan–Venkatesh 2002):
for `1 ≤ k`, `3 * k ≤ m`, a finite nonempty alphabet `β` with `[DecidableEq β]`, and default
symbol `z₀ : β`, there exist a bit-length `M`, an encoder `enc : (Fin m → β) → (Fin M → Bool)`,
coordinate query sets `I : Fin m → Finset (Fin M)`, and local decoders
`dec : ∀ i : Fin m, (I i → Bool) → β` achieving zero-error coordinatewise recovery on all
`k`-sparse vectors over `z₀` within optimal bit-length and query locality bounds. -/
theorem exists_sparse_vector_compressor {m k : ℕ} (hk : 1 ≤ k) (hkm : 3 * k ≤ m)
    {β : Type*} [Fintype β] [Nonempty β] [DecidableEq β] (z₀ : β) :
    ∃ M : ℕ, ∃ enc : (Fin m → β) → (Fin M → Bool),
      ∃ I : Fin m → Finset (Fin M), ∃ dec : ∀ i : Fin m, (I i → Bool) → β,
        M ≤ 15000 * k * (Nat.clog 2 (4 * m / k) + 2) * max 1 (Nat.clog 2 (Fintype.card β)) ∧
        (∀ i : Fin m,
          (I i).card ≤ (6 * (Nat.clog 2 (4 * m / k) + 2)) * max 1 (Nat.clog 2 (Fintype.card β))) ∧
        ∀ v : Fin m → β, (Finset.univ.filter (fun i ↦ v i ≠ z₀)).card ≤ k →
          ∀ i : Fin m, dec i (fun j ↦ enc v j.val) = v i := by
  classical
  let t := Nat.clog 2 (4 * m / k) + 2
  let d := 6 * t
  let B := 2500 * k
  let bSym := bitWidth (Fintype.card β)
  let M := d * B * bSym
  have ht2 : 2 ≤ t := Nat.le_add_left 2 _
  obtain ⟨f, hf⟩ := exists_bipartite_expander hk hkm
  change ∀ U : Finset (Fin m), 1 ≤ U.card → U.card ≤ 3 * k →
    5 * t * U.card < (bipartiteNeighborhood f U).card at hf
  let flatIdx : (Fin d × Fin B) × Fin bSym ≃ Fin M :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin bSym))).trans finProdFinEquiv
  let tableOf : (Fin m → β) → (Fin d × Fin B → β) := fun v p ↦
    let S₀ := Finset.univ.filter (fun i ↦ v i ≠ z₀)
    if hsp : S₀.card ≤ k then
      let h := exists_closed_superset_and_matching hk ht2 f hf S₀ hsp
      let φ := Classical.choose (Classical.choose_spec h)
      if hhit : ∃ q, φ q = p then v (Classical.choose hhit).1.val else z₀
    else
      z₀
  let enc : (Fin m → β) → (Fin M → Bool) := fun v idx ↦
    let (p, l) := flatIdx.symm idx
    symToBits bSym (tableOf v p) l
  let I : Fin m → Finset (Fin M) := fun i ↦
    Finset.univ.image (fun p : Fin d × Fin bSym ↦ flatIdx ((p.1, f p.1 i), p.2))
  let dec : ∀ i : Fin m, (I i → Bool) → β := fun i w ↦
    let g : Fin d → β := fun r ↦
      bitsToSym bSym (fun l : Fin bSym ↦
        w ⟨flatIdx ((r, f r i), l), Finset.mem_image_of_mem _ (Finset.mem_univ (r, l))⟩)
    majorityVote (3 * t) g
  refine ⟨M, enc, I, dec, ?_, ?_, ?_⟩
  · dsimp only [M, d, B, bSym, bitWidth, t]
    exact (by ring : (6 * (Nat.clog 2 (4 * m / k) + 2)) * (2500 * k) *
      max 1 (Nat.clog 2 (Fintype.card β)) =
      15000 * k * (Nat.clog 2 (4 * m / k) + 2) * max 1 (Nat.clog 2 (Fintype.card β))).le
  · intro i
    calc
      (I i).card ≤ (Finset.univ : Finset (Fin d × Fin bSym)).card := Finset.card_image_le
      _ = d * bSym := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro v hsp i
    let S₀ := Finset.univ.filter (fun i ↦ v i ≠ z₀)
    have hsp' : S₀.card ≤ k := hsp
    let hex := exists_closed_superset_and_matching hk ht2 f hf S₀ hsp'
    let S := Classical.choose hex
    have hex₂ := Classical.choose_spec hex
    let φ := Classical.choose hex₂
    obtain ⟨hS₀_sub, hφ_inj, hφ_mem, hheavy⟩ := Classical.choose_spec hex₂
    have htable_eq : ∀ p : Fin d × Fin B,
        tableOf v p = if hhit : ∃ q, φ q = p then v (Classical.choose hhit).1.val else z₀ := by
      intro p; dsimp only [tableOf]; split_ifs <;> rfl
    have hg_eval : ∀ r : Fin d,
        bitsToSym bSym (fun l : Fin bSym ↦
          enc v (flatIdx ((r, f r i), l))) = tableOf v (r, f r i) := fun r ↦ by
      have hbits : (fun l : Fin bSym ↦ enc v (flatIdx ((r, f r i), l))) =
          symToBits bSym (tableOf v (r, f r i)) := by
        ext l; simp only [enc, Equiv.symm_apply_apply]
      rw [hbits, bitsToSym_symToBits (le_two_pow_bitWidth (Fintype.card β))]
    refine majorityVote_eq_of_card_ge (by simp [d]; omega) _ (v i) ?_
    by_cases hiS : i ∈ S
    · let x : ↥S := ⟨i, hiS⟩
      let rOf : Fin (4 * t) → Fin d := fun c ↦ (φ (x, c)).1
      have hrOf_snd : ∀ c : Fin (4 * t), (φ (x, c)).2 = f (rOf c) i := fun c ↦ by
        obtain ⟨j, hj, hfj⟩ := (mem_bipartiteNeighborhood f {x.val} (φ (x, c))).mp (hφ_mem (x, c))
        rw [Finset.mem_singleton] at hj; subst hj; exact hfj.symm
      have hrOf_inj : Function.Injective rOf := fun c₁ c₂ hEq ↦ by
        have hpair : φ (x, c₁) = φ (x, c₂) :=
          Prod.ext hEq
            ((hrOf_snd c₁).trans ((congrArg (fun r ↦ f r i) hEq).trans (hrOf_snd c₂).symm))
        exact ((Prod.mk.injEq _ _ _ _).mp (hφ_inj hpair)).2
      have hsub_img : Finset.univ.image rOf ⊆
          Finset.univ.filter (fun r : Fin d ↦
            bitsToSym bSym (fun l : Fin bSym ↦ enc v (flatIdx ((r, f r i), l))) = v i) := by
        intro r hr
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hg_eval, htable_eq]
        have hφ_eq : φ (x, c) = (rOf c, f (rOf c) i) := Prod.ext rfl (hrOf_snd c)
        split_ifs with hhit
        · rw [hφ_inj ((Classical.choose_spec hhit).trans hφ_eq.symm)]
        · exact absurd ⟨(x, c), hφ_eq⟩ hhit
      calc
        3 * t + 1 ≤ 4 * t := by omega
        _ = (Finset.univ.image rOf).card := by
            rw [Finset.card_image_of_injective _ hrOf_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.card_le_card hsub_img
    · have hvi_z₀ : v i = z₀ := by
        by_contra hne
        exact hiS (hS₀_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      let badR := Finset.univ.filter (fun r : Fin d ↦ (r, f r i) ∈ bipartiteNeighborhood f S)
      have hbadR_lt : badR.card < 2 * t := hheavy i hiS
      have hgood_sub : badRᶜ ⊆
          Finset.univ.filter (fun r : Fin d ↦
            bitsToSym bSym (fun l : Fin bSym ↦ enc v (flatIdx ((r, f r i), l))) = v i) := by
        intro r hr
        have hr_not : (r, f r i) ∉ bipartiteNeighborhood f S :=
          fun hmem ↦ (Finset.mem_compl.mp hr) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ r, ?_⟩
        rw [hg_eval, htable_eq]
        split_ifs with hhit
        · exfalso
          obtain ⟨q, hq⟩ := hhit
          have hq_in : φ q ∈ bipartiteNeighborhood f S :=
            bipartiteNeighborhood_subset_of_subset f
              (Finset.singleton_subset_iff.mpr q.1.property) (hφ_mem q)
          exact hr_not (hq ▸ hq_in)
        · exact hvi_z₀.symm
      have hcompl_card : 4 * t < badRᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        have : d = 6 * t := rfl; omega
      exact (by omega : 3 * t + 1 ≤ 4 * t).trans
        (hcompl_card.le.trans (Finset.card_le_card hgood_sub))

end SparseVectorCompressor

end PaperLib.InformationTheory

end
