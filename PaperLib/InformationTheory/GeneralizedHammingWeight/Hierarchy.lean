module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Hamming

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Coordinate Support of Subcodes and Generalized Hamming Weights

This module develops the coordinate support $\mathrm{Supp}(\mathcal{D})$ of a linear subcode
$\mathcal{D}$ and Victor K. Wei's generalized Hamming weight hierarchy
$d_1(\mathcal{C}) < d_2(\mathcal{C}) < \dots < d_k(\mathcal{C})$ of a linear code $\mathcal{C}$
over an arbitrary field, together with shortening characterizations, monomial and reindexing
invariance, the generalized Singleton bound, the MDS specialization, the Tsfasman–Vlăduț
generalized Plotkin bound over finite fields, and concrete binary sharpness and non-vacuity
witnesses under standard Lean axioms.

## Main definitions

* `TauCeti.subcodeSupport`: coordinate support
  $\mathrm{Supp}(\mathcal{D}) = \{j \mid \exists c \in \mathcal{D},\ c_j \neq 0\}$ of a linear
  subcode $\mathcal{D}$.
* `TauCeti.generalizedHammingWeight`: the $r$-th generalized Hamming weight $d_r(\mathcal{C})$ of
  a linear code $\mathcal{C}$ (returning the totalized default `0` when $r > \dim_F \mathcal{C}$
  in the finite-dimensional case).

## Main results

* Coordinate support lattice API and shortening bridges (`TauCeti.subcodeSupport_def`,
  `TauCeti.mem_subcodeSupport`, `TauCeti.subcodeSupport_sup`, `TauCeti.subcodeSupport_biSup`,
  `TauCeti.finrank_le_finrank_shorten_of_subcodeSupport_subset`,
  `TauCeti.exists_subcode_finrank_eq_and_subcodeSupport_subset`).
* Shortening characterization, attainment, minimum distance bridge, top weight, generalized
  Singleton bound, and MDS specialization (`TauCeti.generalizedHammingWeight_le_iff_exists_shorten`,
  `TauCeti.exists_subcode_ncard_subcodeSupport_eq`, `TauCeti.le_generalizedHammingWeight_iff`,
  `TauCeti.generalizedHammingWeight_one_eq_hammingMinDist`,
  `TauCeti.generalizedHammingWeight_lt_succ`, `TauCeti.generalizedHammingWeight_strictMonoOn`,
  `TauCeti.generalizedHammingWeight_finrank_eq_ncard_subcodeSupport`,
  `TauCeti.generalizedHammingWeight_le_card_sub_finrank_add`,
  `TauCeti.generalizedHammingWeight_eq_of_isMDS`).
* Additional hierarchy API, unconditional minimum distance bridge, and equivalence invariance (in
  `PaperLib.InformationTheory.GeneralizedHammingWeight`):
  `generalizedHammingWeight_eq_zero_of_finrank_lt`, `generalizedHammingWeight_bot`,
  `generalizedHammingWeight_le_ncard_subcodeSupport_finrank`, `generalizedHammingWeight_pos_iff`,
  `generalizedHammingWeight_le_ncard_subcodeSupport_self`,
  `generalizedHammingWeight_le_fintypeCard`, `generalizedHammingWeight_one`,
  `generalizedHammingWeight_eq_of_isMonomialEquivalent`, `generalizedHammingWeight_reindex`,
  `strictMonoOn_generalizedHammingWeight`, `generalizedHammingWeight_add_le`.
* Tsfasman–Vlăduț generalized Plotkin bound over finite fields (in
  `PaperLib.InformationTheory.GeneralizedHammingWeight`):
  `generalizedHammingWeight_mul_pow_sub_one_le_ncard`,
  `generalizedHammingWeight_mul_pow_sub_one_le`, `generalizedHammingWeight_le_div_pow_sub_one`,
  `generalizedHammingWeight_le_plotkin`.
* Concrete binary sharpness and non-vacuity witnesses on `[3, 2, 2]_2`, `[3, 1, 3]_2`, and
  `[3, 2, 1]_2` codes (in `PaperLib.InformationTheory.GeneralizedHammingWeight`):
  `generalizedHammingWeight_singleParityCheckCode_fin_three_one`,
  `generalizedHammingWeight_singleParityCheckCode_fin_three_two`,
  `generalizedHammingWeight_singleParityCheckCode_fin_three_plotkin_eq`,
  `generalizedHammingWeight_repetitionCode_fin_three_one`,
  `exists_fullSupport_generalizedHammingWeight_lt_plotkin`.

## References

* Victor K. Wei, *Generalized Hamming weights for linear codes*, IEEE Trans. Inform. Theory
  37 (1991), no. 5, 1412–1418, `doi:10.1109/18.133259`.
* Victor K. Wei and Kyeongcheol Yang, *On the generalized Hamming weights of product codes*, IEEE
  Trans. Inform. Theory 39 (1993), no. 5, 1709–1713, `doi:10.1109/18.259662`.
* Michael A. Tsfasman and Serge G. Vlăduț, *Geometric approach to higher weights*, IEEE Trans.
  Inform. Theory 41 (1995), no. 6, 1564–1588, `doi:10.1109/18.476213`.
* W. Cary Huffman and Vera Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, `ISBN 978-0-521-78280-7`.
* Florence J. MacWilliams and Neil J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland, 1977, `doi:10.1016/s0924-6509(08)x7030-8`.

## Tags

coding theory, linear codes, generalized Hamming weights, Wei hierarchy, generalized Singleton
bound, Tsfasman-Vladut Plotkin bound
-/

public section

namespace TauCeti

/-! ### Coordinate support of a linear subcode -/

section SubcodeSupport

variable {R F ι : Type*}

/-- Coordinate support $\mathrm{Supp}(D) = \{i \in \iota \mid \exists c \in D,\ c_i \neq 0\}$ of a
linear code $D \le (\iota \to R)$. -/
def subcodeSupport [Semiring R] (D : LinearCode R ι) : Set ι :=
  {i : ι | ∃ c ∈ D, c i ≠ 0}

/-- Defining equation for `subcodeSupport`. -/
theorem subcodeSupport_def [Semiring R] (D : LinearCode R ι) :
    subcodeSupport D = {i : ι | ∃ c ∈ D, c i ≠ 0} := by
  rfl

/-- Coordinate `i` belongs to `subcodeSupport D` iff some codeword in `D` is nonzero at `i`. -/
@[simp, grind =]
theorem mem_subcodeSupport [Semiring R] {D : LinearCode R ι} {i : ι} :
    i ∈ subcodeSupport D ↔ ∃ c ∈ D, c i ≠ 0 := by
  rfl

/-- The support of a subcode is the union of the supports of its codewords. -/
theorem subcodeSupport_eq_biUnion_support [Semiring R] (D : LinearCode R ι) :
    subcodeSupport D = ⋃ c ∈ D, Function.support c := by
  ext i
  simp [Function.mem_support]

/-- The zero subcode has empty coordinate support. -/
@[simp, grind =]
theorem subcodeSupport_bot [Semiring R] :
    subcodeSupport (⊥ : LinearCode R ι) = ∅ := by
  ext i
  simp

/-- Coordinate support is monotone with respect to subcode inclusion. -/
theorem subcodeSupport_mono [Semiring R] {C D : LinearCode R ι} (hCD : C ≤ D) :
    subcodeSupport C ⊆ subcodeSupport D :=
  fun _ ⟨c, hc, hci⟩ ↦ ⟨c, hCD hc, hci⟩

/-- Every codeword `c ∈ D` has support contained in `subcodeSupport D`. -/
theorem support_subset_subcodeSupport [Semiring R] {D : LinearCode R ι} {c : ι → R}
    (hc : c ∈ D) : Function.support c ⊆ subcodeSupport D :=
  fun _ hi ↦ ⟨c, hc, hi⟩

/-- The support of a sum of two linear codes is the union of their supports. -/
@[simp, grind =]
theorem subcodeSupport_sup [Ring R] (C D : LinearCode R ι) :
    subcodeSupport (C ⊔ D) = subcodeSupport C ∪ subcodeSupport D := by
  ext i
  constructor
  · rintro ⟨x, hx, hxi⟩
    rcases Submodule.mem_sup.mp hx with ⟨c, hc, d, hd, rfl⟩
    by_cases hci : c i = 0
    · exact Or.inr ⟨d, hd, fun hdi ↦ hxi (by simp [hci, hdi])⟩
    · exact Or.inl ⟨c, hc, hci⟩
  · rintro (⟨c, hc, hci⟩ | ⟨d, hd, hdi⟩)
    · exact ⟨c, Submodule.mem_sup_left hc, hci⟩
    · exact ⟨d, Submodule.mem_sup_right hd, hdi⟩

/-- The support of a finite supremum of linear codes is the union of their supports. -/
theorem subcodeSupport_biSup [Ring R] {α : Type*} (s : Finset α) (V : α → LinearCode R ι) :
    subcodeSupport (⨆ a ∈ s, V a) = ⋃ a ∈ s, subcodeSupport (V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ha ih =>
    rw [Finset.iSup_insert, subcodeSupport_sup, ih, Finset.set_biUnion_insert]

/-- Over a field, the support of the span of a single word `c` equals `Function.support c`. -/
@[simp, grind =]
theorem subcodeSupport_span_singleton [Field F] (c : ι → F) :
    subcodeSupport (Submodule.span F ({c} : Set (ι → F))) = Function.support c := by
  ext i
  simp only [mem_subcodeSupport, Submodule.mem_span_singleton, Function.mem_support]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, hai⟩ ↦ right_ne_zero_of_mul hai,
    fun hci ↦ ⟨c, ⟨1, one_smul F c⟩, hci⟩⟩

/-- `subcodeSupport D ⊆ S` holds iff every codeword of `D` vanishes outside `S`. -/
theorem subcodeSupport_subset_iff [Semiring R] {D : LinearCode R ι} {S : Set ι} :
    subcodeSupport D ⊆ S ↔ ∀ c ∈ D, ∀ i ∉ S, c i = 0 := by
  refine ⟨fun h c hc i hiS ↦ ?_, fun h i ⟨c, hc, hci⟩ ↦ ?_⟩
  · by_contra hci
    exact hiS (h ⟨c, hc, hci⟩)
  · by_contra hiS
    exact hci (h c hc i hiS)

/-- The cardinality of `subcodeSupport D` never exceeds `Fintype.card ι`. -/
theorem ncard_subcodeSupport_le_card [Semiring R] [Fintype ι] (D : LinearCode R ι) :
    (subcodeSupport D).ncard ≤ Fintype.card ι := by
  simpa using Set.ncard_le_ncard (Set.subset_univ (subcodeSupport D))

/-- If `D ≤ C` is supported inside `S`, then `finrank F D ≤ finrank F (shorten C S)`. -/
theorem finrank_le_finrank_shorten_of_subcodeSupport_subset [Field F] [Finite ι]
    {C D : LinearCode F ι} {S : Set ι} (hDC : D ≤ C) (hsupp : subcodeSupport D ⊆ S) :
    Module.finrank F D ≤ Module.finrank F (shorten C S) := by
  let _ := Fintype.ofFinite ι
  rw [finrank_shorten_eq]
  refine Submodule.finrank_mono (le_inf hDC fun c hc ↦ Submodule.mem_pi.mpr fun i hi ↦ ?_)
  simp [subcodeSupport_subset_iff.mp hsupp c hc i hi]

/-- Every linear code `C` contains a subcode `D ≤ C` of any prescribed dimension
`r ≤ Module.finrank F C`. -/
theorem exists_subcode_finrank_eq [Field F] [Finite ι] (C : LinearCode F ι) {r : ℕ}
    (hr : r ≤ Module.finrank F C) :
    ∃ D : LinearCode F ι, D ≤ C ∧ Module.finrank F D = r := by
  let _ := Fintype.ofFinite ι
  obtain ⟨s, hscard, hsli⟩ := exists_finset_linearIndependent_of_le_finrank hr
  let D₀ : Submodule F C := Submodule.span F (Set.range (Subtype.val : s → C))
  have hdim₀ : Module.finrank F D₀ = r := by
    have hli := (linearIndependent_iff_card_eq_finrank_span (R := F)).mp hsli
    rw [Set.finrank] at hli
    simpa [D₀, hscard] using hli.symm
  refine ⟨D₀.map C.subtype, Submodule.map_subtype_le C D₀, ?_⟩
  rwa [Submodule.finrank_map_subtype_eq]

/-- If `r ≤ Module.finrank F (shorten C S)`, then `C` contains an `r`-dimensional subcode `D`
supported inside `S`. -/
theorem exists_subcode_finrank_eq_and_subcodeSupport_subset [Field F] [Finite ι]
    (C : LinearCode F ι) {S : Set ι} {r : ℕ} (hr : r ≤ Module.finrank F (shorten C S)) :
    ∃ D : LinearCode F ι, D ≤ C ∧ Module.finrank F D = r ∧ subcodeSupport D ⊆ S := by
  let _ := Fintype.ofFinite ι
  let N : LinearCode F ι := C ⊓ Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule F F)
  have hrN : r ≤ Module.finrank F N := by rwa [finrank_shorten_eq] at hr
  obtain ⟨D, hDN, hdim⟩ := exists_subcode_finrank_eq N hrN
  refine ⟨D, hDN.trans inf_le_left, hdim, subcodeSupport_subset_iff.mpr fun c hc i hiS ↦ ?_⟩
  have hcN : c ∈ N := hDN hc
  have hpi := Submodule.mem_pi.mp hcN.2 i hiS
  simpa using hpi

end SubcodeSupport

/-! ### Generalized Hamming weights and hierarchy properties -/

section GeneralizedHammingWeight

variable {F ι : Type*} [Field F]

/-- The $r$-th generalized Hamming weight $d_r(C)$ of a linear code $C \le (\iota \to F)$, defined
as the minimum support cardinality over all $r$-dimensional subcodes $D \le C$. -/
noncomputable def generalizedHammingWeight (C : LinearCode F ι) (r : ℕ) : ℕ :=
  sInf {w : ℕ | ∃ D : LinearCode F ι, D ≤ C ∧ Module.finrank F D = r ∧ (subcodeSupport D).ncard = w}

/-- Defining equation for `generalizedHammingWeight`. -/
theorem generalizedHammingWeight_def (C : LinearCode F ι) (r : ℕ) :
    generalizedHammingWeight C r =
      sInf {w : ℕ | ∃ D : LinearCode F ι,
        D ≤ C ∧ Module.finrank F D = r ∧ (subcodeSupport D).ncard = w} := by
  rfl

/-- The 0-th generalized Hamming weight of any linear code is `0`. -/
@[simp, grind =]
theorem generalizedHammingWeight_zero (C : LinearCode F ι) :
    generalizedHammingWeight C 0 = 0 := by
  rw [generalizedHammingWeight_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨⊥, bot_le, by simp, by simp⟩)

/-- Every `r`-dimensional subcode `D ≤ C` upper-bounds `generalizedHammingWeight C r` by its
support size. -/
theorem generalizedHammingWeight_le_ncard_subcodeSupport {C D : LinearCode F ι} {r : ℕ}
    (hDC : D ≤ C) (hdim : Module.finrank F D = r) :
    generalizedHammingWeight C r ≤ (subcodeSupport D).ncard := by
  rw [generalizedHammingWeight_def]
  exact Nat.sInf_le ⟨D, hDC, hdim, rfl⟩

/-- When `r ≤ Module.finrank F C`, some `r`-dimensional subcode `D ≤ C` attains
`generalizedHammingWeight C r`. -/
theorem exists_subcode_ncard_subcodeSupport_eq [Finite ι] (C : LinearCode F ι) {r : ℕ}
    (hr : r ≤ Module.finrank F C) :
    ∃ D : LinearCode F ι,
      D ≤ C ∧ Module.finrank F D = r ∧ (subcodeSupport D).ncard = generalizedHammingWeight C r := by
  rw [generalizedHammingWeight_def]
  obtain ⟨D₀, hD₀C, hdim₀⟩ := exists_subcode_finrank_eq C hr
  exact Nat.sInf_mem (s := {w : ℕ | ∃ D : LinearCode F ι,
    D ≤ C ∧ Module.finrank F D = r ∧ (subcodeSupport D).ncard = w})
    ⟨(subcodeSupport D₀).ncard, D₀, hD₀C, hdim₀, rfl⟩

/-- Lower-bound characterization of `generalizedHammingWeight C r` when `r ≤ Module.finrank F C`. -/
theorem le_generalizedHammingWeight_iff [Finite ι] {C : LinearCode F ι} {r m : ℕ}
    (hr : r ≤ Module.finrank F C) :
    m ≤ generalizedHammingWeight C r ↔
      ∀ D : LinearCode F ι, D ≤ C → Module.finrank F D = r → m ≤ (subcodeSupport D).ncard := by
  refine ⟨fun hm D hDC hdim ↦ hm.trans (generalizedHammingWeight_le_ncard_subcodeSupport hDC hdim),
    fun h ↦ ?_⟩
  obtain ⟨D, hDC, hdim, hsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hr
  exact hsupp ▸ h D hDC hdim

/-- Monotonicity in the ambient code: if `C ≤ C'`, then `d_r(C') ≤ d_r(C)` whenever
`r ≤ Module.finrank F C`. -/
theorem generalizedHammingWeight_anti [Finite ι] {C C' : LinearCode F ι} {r : ℕ}
    (hCC' : C ≤ C') (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C' r ≤ generalizedHammingWeight C r := by
  obtain ⟨D, hDC, hdim, hsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hr
  exact hsupp ▸ generalizedHammingWeight_le_ncard_subcodeSupport (hDC.trans hCC') hdim

/-- Every generalized Hamming weight `d_r(C)` (`r ≤ finrank F C`) is bounded by `Fintype.card ι`. -/
theorem generalizedHammingWeight_le_card [Fintype ι] (C : LinearCode F ι) {r : ℕ}
    (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r ≤ Fintype.card ι := by
  obtain ⟨D, _, _, hsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hr
  exact hsupp ▸ ncard_subcodeSupport_le_card D

/-- Shortening characterization of GHW upper bounds: for `r ≤ finrank F C` and `s ≤ card ι`,
`d_r(C) ≤ s` iff some `s`-coordinate subset `S` has `r ≤ finrank F (shorten C S)`. -/
theorem generalizedHammingWeight_le_iff_exists_shorten [Fintype ι] {C : LinearCode F ι} {r s : ℕ}
    (hr : r ≤ Module.finrank F C) (hs : s ≤ Fintype.card ι) :
    generalizedHammingWeight C r ≤ s ↔
      ∃ S : Set ι, S.ncard = s ∧ r ≤ Module.finrank F (shorten C S) := by
  classical
  constructor
  · intro hle
    obtain ⟨D, hDC, hdim, hsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hr
    let T : Finset ι := (subcodeSupport D).toFinset
    have hTcard : T.card ≤ s := by
      rw [← Set.ncard_eq_toFinset_card' (subcodeSupport D), hsupp]
      exact hle
    obtain ⟨U, hTU, hUcard⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hTcard (by simpa using hs)
    refine ⟨(U : Set ι), by simpa using hUcard, ?_⟩
    rw [← hdim]
    exact finrank_le_finrank_shorten_of_subcodeSupport_subset hDC
      fun i hi ↦ Finset.mem_coe.mpr (hTU (Set.mem_toFinset.mpr hi))
  · rintro ⟨S, hScard, hrS⟩
    obtain ⟨D, hDC, hdim, hDS⟩ := exists_subcode_finrank_eq_and_subcodeSupport_subset C hrS
    exact (generalizedHammingWeight_le_ncard_subcodeSupport hDC hdim).trans
      ((Set.ncard_le_ncard hDS).trans hScard.le)

/-- The first generalized Hamming weight of a nonzero linear code equals its minimum Hamming
distance: $d_1(C) = d_{\min}(C)$. -/
theorem generalizedHammingWeight_one_eq_hammingMinDist [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    generalizedHammingWeight C 1 = (C : Set (ι → F)).hammingMinDist := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hr : 1 ≤ Module.finrank F C := Module.finrank_pos
  apply le_antisymm
  · have hE : C.toAddSubgroup ≠ ⊥ := fun h ↦
      hC (Submodule.toAddSubgroup_injective (by simpa using h))
    obtain ⟨c, hcE, hc0, hdist⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hE
    have hcC : c ∈ C := hcE
    let D : LinearCode F ι := Submodule.span F ({c} : Set (ι → F))
    have hDC : D ≤ C := by simpa [D, Submodule.span_singleton_le_iff_mem] using hcC
    have hdim : Module.finrank F D = 1 := finrank_span_singleton hc0
    calc
      generalizedHammingWeight C 1 ≤ (subcodeSupport D).ncard :=
        generalizedHammingWeight_le_ncard_subcodeSupport hDC hdim
      _ = hammingNorm c := by
        rw [subcodeSupport_span_singleton, ← hammingNorm_eq_ncard_support]
      _ = (C : Set (ι → F)).hammingMinDist := hdist
  · rw [le_generalizedHammingWeight_iff hr]
    intro D hDC hdim
    obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank F D)
    have hv_val : (v : ι → F) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    calc
      (C : Set (ι → F)).hammingMinDist ≤ hammingNorm (v : ι → F) :=
        Set.hammingMinDist_le_hammingNorm C.zero_mem (hDC v.property) hv_val
      _ = (Function.support (v : ι → F)).ncard := hammingNorm_eq_ncard_support _
      _ ≤ (subcodeSupport D).ncard := Set.ncard_le_ncard (support_subset_subcodeSupport v.property)

/-- Strict one-step monotonicity of generalized Hamming weights: $d_r(C) < d_{r+1}(C)$ for
$r + 1 \le \mathrm{finrank}_F(C)$. -/
theorem generalizedHammingWeight_lt_succ [Finite ι] (C : LinearCode F ι) {r : ℕ}
    (hr : r + 1 ≤ Module.finrank F C) :
    generalizedHammingWeight C r < generalizedHammingWeight C (r + 1) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨D, hDC, hdim, hsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hr
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank F D)
  have hv_fun : (v : ι → F) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, (v : ι → F) i₀ ≠ 0 := Function.ne_iff.mp hv_fun
  have hi₀_supp : i₀ ∈ subcodeSupport D := ⟨v, v.property, hi₀⟩
  let φ : D →ₗ[F] F := (LinearMap.proj i₀).comp D.subtype
  have hrange_top : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun a _ ↦
    ⟨(a / (v : ι → F) i₀) • v, by simp [φ, div_mul_cancel₀ a hi₀]⟩
  have hker_dim : Module.finrank F (LinearMap.ker φ) = r := by
    have hrn := φ.finrank_range_add_finrank_ker
    rw [hrange_top, finrank_top, Module.finrank_self, hdim] at hrn
    omega
  let D' : LinearCode F ι := (LinearMap.ker φ).map D.subtype
  have hD'C : D' ≤ C := (Submodule.map_subtype_le D _).trans hDC
  have hD'dim : Module.finrank F D' = r := by rwa [Submodule.finrank_map_subtype_eq]
  have hsub : subcodeSupport D' ⊆ subcodeSupport D \ {i₀} := by
    rintro j ⟨w, hw, hwj⟩
    rcases Submodule.mem_map.mp hw with ⟨u, hu_ker, rfl⟩
    refine ⟨⟨u, u.property, hwj⟩, fun hji₀ ↦ hwj ?_⟩
    subst hji₀
    exact LinearMap.mem_ker.mp hu_ker
  have hnc_pos : 0 < (subcodeSupport D).ncard := (Set.ncard_pos).mpr ⟨i₀, hi₀_supp⟩
  have hlt : (subcodeSupport D').ncard < (subcodeSupport D).ncard := by
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_sdiff_singleton_of_mem hi₀_supp] at hle
    omega
  exact (generalizedHammingWeight_le_ncard_subcodeSupport hD'C hD'dim).trans_lt (hsupp ▸ hlt)

/-- Strict monotonicity of `generalizedHammingWeight C` across `0 ≤ i < j ≤ finrank F C`. -/
theorem generalizedHammingWeight_strictMonoOn [Finite ι] (C : LinearCode F ι) {i j : ℕ}
    (hij : i < j) (hj : j ≤ Module.finrank F C) :
    generalizedHammingWeight C i < generalizedHammingWeight C j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact generalizedHammingWeight_lt_succ C hj
    · exact (ih hlt (by omega)).trans (generalizedHammingWeight_lt_succ C hj)

/-- Singleton-type lower bound: `r ≤ d_r(C)` whenever `r ≤ Module.finrank F C`. -/
theorem le_generalizedHammingWeight_self [Finite ι] (C : LinearCode F ι) {r : ℕ}
    (hr : r ≤ Module.finrank F C) :
    r ≤ generalizedHammingWeight C r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlt := generalizedHammingWeight_lt_succ C hr
    have hprev := ih (by omega)
    omega

/-- In particular, `1 ≤ d_r(C)` whenever `1 ≤ r ≤ finrank F C`. -/
theorem one_le_generalizedHammingWeight [Finite ι] (C : LinearCode F ι) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    1 ≤ generalizedHammingWeight C r :=
  hr1.trans (le_generalizedHammingWeight_self C hr)

/-- The top generalized Hamming weight $d_k(C)$ equals $|\mathrm{Supp}(C)|$. -/
theorem generalizedHammingWeight_finrank_eq_ncard_subcodeSupport [Finite ι] (C : LinearCode F ι) :
    generalizedHammingWeight C (Module.finrank F C) = (subcodeSupport C).ncard := by
  refine le_antisymm (generalizedHammingWeight_le_ncard_subcodeSupport le_rfl rfl) ?_
  rw [le_generalizedHammingWeight_iff le_rfl]
  intro D hDC hdim
  rw [Submodule.eq_of_le_of_finrank_eq hDC hdim]

/-- The top generalized Hamming weight $d_k(C)$ equals `Fintype.card ι` iff `C` has full support. -/
theorem generalizedHammingWeight_finrank_eq_card_iff [Fintype ι] (C : LinearCode F ι) :
    generalizedHammingWeight C (Module.finrank F C) = Fintype.card ι ↔
      subcodeSupport C = Set.univ := by
  rw [generalizedHammingWeight_finrank_eq_ncard_subcodeSupport]
  exact ⟨fun hcard ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hcard]),
    fun huniv ↦ by simp [huniv]⟩

/-- Generalized Singleton bound: $d_r(C) \le n - k + r$ for every $r \le k$. -/
theorem generalizedHammingWeight_le_card_sub_finrank_add [Fintype ι] (C : LinearCode F ι) {r : ℕ}
    (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r ≤ Fintype.card ι - Module.finrank F C + r := by
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  suffices ∀ t : ℕ, r + t ≤ Module.finrank F C →
      generalizedHammingWeight C r + t ≤ generalizedHammingWeight C (r + t) by
    have hstep := this (Module.finrank F C - r) (by omega)
    have htop := generalizedHammingWeight_le_card C
      (by omega : r + (Module.finrank F C - r) ≤ Module.finrank F C)
    omega
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (by omega)
    have hlt := generalizedHammingWeight_lt_succ C (by omega : (r + t) + 1 ≤ Module.finrank F C)
    have hadd : r + (t + 1) = (r + t) + 1 := by omega
    rw [hadd]
    omega

/-- For an MDS code `C`, every generalized Hamming weight attains the generalized Singleton bound:
$d_r(C) = n - k + r$ for all $1 \le r \le k$. -/
theorem generalizedHammingWeight_eq_of_isMDS [Fintype ι] [DecidableEq F] {C : LinearCode F ι}
    (hMDS : IsMDS C) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r = Fintype.card ι - Module.finrank F C + r := by
  rcases (isMDS_def C).mp hMDS with ⟨hC, hsing⟩
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  apply le_antisymm (generalizedHammingWeight_le_card_sub_finrank_add C hr)
  have hd1 : generalizedHammingWeight C 1 = Fintype.card ι - Module.finrank F C + 1 := by
    rw [generalizedHammingWeight_one_eq_hammingMinDist hC]
    omega
  suffices ∀ j : ℕ, 1 ≤ j → j ≤ Module.finrank F C →
      Fintype.card ι - Module.finrank F C + j ≤ generalizedHammingWeight C j from
    this r hr1 hr
  intro j hj1 hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simpa using hd1.ge
    · have hprev := ih hpos (by omega)
      have hlt := generalizedHammingWeight_lt_succ C hj
      omega

end GeneralizedHammingWeight

end TauCeti

/-! ### Additional hierarchy properties, Tsfasman–Vlăduț Plotkin bound, and witnesses -/

namespace PaperLib.InformationTheory.GeneralizedHammingWeight

open TauCeti Finset Function Set

section BasicAndInvariance

variable {F ι : Type*} [Field F]

/-- If `C` is finite-dimensional and `r` strictly exceeds `Module.finrank F C`, then
`generalizedHammingWeight C r` returns the totalized default `0`. -/
theorem generalizedHammingWeight_eq_zero_of_finrank_lt
    {C : LinearCode F ι} [Module.Finite F C] {r : ℕ}
    (hr : Module.finrank F C < r) :
    generalizedHammingWeight C r = 0 := by
  rw [generalizedHammingWeight_def]
  refine Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem fun w hw ↦ ?_))
  rcases hw with ⟨D, hDC, hrD, -⟩
  have hle : Module.finrank F D ≤ Module.finrank F C :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hDC)
  omega

/-- Every generalized Hamming weight of the zero code `⊥` is `0`. -/
@[simp]
theorem generalizedHammingWeight_bot (r : ℕ) :
    generalizedHammingWeight (⊥ : LinearCode F ι) r = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact generalizedHammingWeight_zero ⊥
  · rw [generalizedHammingWeight_def]
    refine Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem fun w hw ↦ ?_))
    rcases hw with ⟨D, hDC, hrD, -⟩
    have hD : D = ⊥ := le_bot_iff.mp hDC
    rw [hD, finrank_bot] at hrD
    omega

/-- The generalized Hamming weight of `C` at dimension `Module.finrank F D` is bounded above by
`(subcodeSupport D).ncard` for every subcode `D ≤ C`. -/
theorem generalizedHammingWeight_le_ncard_subcodeSupport_finrank
    {C D : LinearCode F ι} (hDC : D ≤ C) :
    generalizedHammingWeight C (Module.finrank F D) ≤ (subcodeSupport D).ncard :=
  TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC rfl

/-- The `r`-th generalized Hamming weight of `C` is strictly positive if and only if
`1 ≤ r ∧ r ≤ Module.finrank F C`. -/
theorem generalizedHammingWeight_pos_iff [Finite ι] {C : LinearCode F ι} {r : ℕ} :
    0 < generalizedHammingWeight C r ↔ 1 ≤ r ∧ r ≤ Module.finrank F C := by
  constructor
  · intro hpos
    by_contra hnot
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp at hpos
    · have hlt : Module.finrank F C < r := by omega
      rw [generalizedHammingWeight_eq_zero_of_finrank_lt hlt] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨hr1, hrk⟩
    obtain ⟨D, -, hrD, hcard⟩ := exists_subcode_ncard_subcodeSupport_eq C hrk
    have hDne : D ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hrD
      omega
    obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDne
    obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx0
    have hi : i ∈ subcodeSupport D := mem_subcodeSupport.mpr ⟨x, hxD, hxi⟩
    rw [← hcard]
    exact (Set.ncard_pos (Set.toFinite (subcodeSupport D))).mpr ⟨i, hi⟩

/-- Every generalized Hamming weight of `C` is bounded above by `(subcodeSupport C).ncard`. -/
theorem generalizedHammingWeight_le_ncard_subcodeSupport_self [Finite ι]
    (C : LinearCode F ι) (r : ℕ) :
    generalizedHammingWeight C r ≤ (subcodeSupport C).ncard := by
  rcases le_or_gt r (Module.finrank F C) with hr | hr
  · obtain ⟨D, hDC, -, hcard⟩ := exists_subcode_ncard_subcodeSupport_eq C hr
    rw [← hcard]
    exact Set.ncard_le_ncard (subcodeSupport_mono hDC)
  · rw [generalizedHammingWeight_eq_zero_of_finrank_lt hr]
    exact Nat.zero_le _

/-- Every generalized Hamming weight of `C` is bounded above by the block length
`Fintype.card ι`. -/
theorem generalizedHammingWeight_le_fintypeCard [Fintype ι]
    (C : LinearCode F ι) (r : ℕ) :
    generalizedHammingWeight C r ≤ Fintype.card ι :=
  (generalizedHammingWeight_le_ncard_subcodeSupport_self C r).trans
    (ncard_subcodeSupport_le_card C)

/-- The first generalized Hamming weight equals the minimum Hamming distance for every linear
code `C`, including `C = ⊥` where both equal `0`. -/
theorem generalizedHammingWeight_one [Fintype ι] [DecidableEq F] (C : LinearCode F ι) :
    generalizedHammingWeight C 1 = (C : Set (ι → F)).hammingMinDist := by
  by_cases hC : C = ⊥
  · subst hC
    rw [generalizedHammingWeight_bot, Submodule.bot_coe,
      Set.hammingMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton]
  · exact generalizedHammingWeight_one_eq_hammingMinDist hC

private lemma subcodeSupport_map_monomialEquiv {κ : Type*} (u : ι → Fˣ) (e : ι ≃ κ)
    (D : LinearCode F ι) :
    subcodeSupport (D.map (monomialEquiv u e).toLinearMap) = e '' subcodeSupport D := by
  ext j
  simp only [mem_subcodeSupport, Submodule.mem_map, LinearEquiv.coe_toLinearMap, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hxD, rfl⟩, hne⟩
    rw [monomialEquiv_apply] at hne
    refine ⟨e.symm j, ⟨x, hxD, right_ne_zero_of_mul hne⟩, e.apply_symm_apply j⟩
  · rintro ⟨i, ⟨x, hxD, hxi⟩, rfl⟩
    refine ⟨monomialEquiv u e x, ⟨x, hxD, rfl⟩, ?_⟩
    rw [monomialEquiv_apply, e.symm_apply_apply]
    exact mul_ne_zero (Units.ne_zero (u i)) hxi

/-- Monomially equivalent linear codes have identical generalized Hamming weights at every
dimension `r`. -/
theorem generalizedHammingWeight_eq_of_isMonomialEquivalent {κ : Type*}
    {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsMonomialEquivalent C D) (r : ℕ) :
    generalizedHammingWeight C r = generalizedHammingWeight D r := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  let φ : (ι → F) ≃ₗ[F] (κ → F) := monomialEquiv u e
  rw [generalizedHammingWeight_def, generalizedHammingWeight_def]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨E, hEC, hEr, hw⟩
    refine ⟨E.map φ.toLinearMap, Submodule.map_mono hEC, ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq, hEr]
    · rw [subcodeSupport_map_monomialEquiv, Set.ncard_image_of_injective _ e.injective, hw]
  · rintro ⟨E', hE'D, hE'r, hw⟩
    let E : LinearCode F ι := E'.map φ.symm.toLinearMap
    have hE'eq : E.map φ.toLinearMap = E' := by
      dsimp [E]
      rw [← Submodule.map_comp]
      change E'.map (φ.symm.trans φ).toLinearMap = E'
      simp
    have hEC : E ≤ C := by
      rintro x ⟨y, hyE', rfl⟩
      rcases hE'D hyE' with ⟨z, hzC, hyz⟩
      change φ.symm y ∈ C
      rw [φ.symm_apply_eq.mpr hyz.symm]
      exact hzC
    refine ⟨E, hEC, ?_, ?_⟩
    · dsimp [E]
      rw [LinearEquiv.finrank_map_eq, hE'r]
    · rw [← hw, ← Set.ncard_image_of_injective (subcodeSupport E) e.injective,
        ← subcodeSupport_map_monomialEquiv u e E, hE'eq]

/-- Coordinate reindexing preserves every generalized Hamming weight. -/
theorem generalizedHammingWeight_reindex {κ : Type*}
    (C : LinearCode F ι) (e : κ ≃ ι) (r : ℕ) :
    generalizedHammingWeight (TauCeti.reindex C e) r = generalizedHammingWeight C r :=
  generalizedHammingWeight_eq_of_isMonomialEquivalent
    (isPermutationEquivalent_reindex C e).isMonomialEquivalent r

/-- **Wei's hierarchy**: `generalizedHammingWeight C` is strictly increasing on
`Set.Iic (Module.finrank F C)`. -/
theorem strictMonoOn_generalizedHammingWeight [Finite ι] (C : LinearCode F ι) :
    StrictMonoOn (generalizedHammingWeight C) (Set.Iic (Module.finrank F C)) :=
  fun _ _ _ hb hab ↦ generalizedHammingWeight_strictMonoOn C hab hb

/-- Difference form of Wei's monotonicity: `generalizedHammingWeight C r + m ≤
generalizedHammingWeight C (r + m)` whenever `r + m ≤ Module.finrank F C`. -/
theorem generalizedHammingWeight_add_le [Finite ι] {C : LinearCode F ι} {r m : ℕ}
    (hrm : r + m ≤ Module.finrank F C) :
    generalizedHammingWeight C r + m ≤ generalizedHammingWeight C (r + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt := generalizedHammingWeight_lt_succ C (r := r + m)
      (by simpa [add_assoc] using hrm)
    have h1 := ih (by omega)
    rw [show r + (m + 1) = r + m + 1 by omega]
    omega

end BasicAndInvariance

section GeneralizedPlotkin

variable {F ι : Type*} [Field F] [Fintype F]

private lemma card_linearIndependent_fin (W : Type*) [AddCommGroup W] [Module F W]
    [Finite W] (r : ℕ) :
    Nat.card {v : Fin r → W // LinearIndependent F v} =
      ∏ j ∈ Finset.range r, (Fintype.card F ^ Module.finrank F W - Fintype.card F ^ j) := by
  rcases le_or_gt r (Module.finrank F W) with hr | hr
  · rw [card_linearIndependent hr,
      Fin.prod_univ_eq_prod_range
        (fun j ↦ Fintype.card F ^ Module.finrank F W - Fintype.card F ^ j)]
  · have hempty : IsEmpty {v : Fin r → W // LinearIndependent F v} :=
      ⟨fun ⟨v, hv⟩ ↦ by
        have hle : Fintype.card (Fin r) ≤ Module.finrank F W := hv.fintype_card_le_finrank
        rw [Fintype.card_fin] at hle
        omega⟩
    have hmem : Module.finrank F W ∈ Finset.range r := Finset.mem_range.mpr hr
    have hprod : ∏ j ∈ Finset.range r,
        (Fintype.card F ^ Module.finrank F W - Fintype.card F ^ j) = 0 :=
      Finset.prod_eq_zero hmem (Nat.sub_self _)
    rw [Nat.card_of_isEmpty, hprod]

private noncomputable def indepTuples (W : Type*) [AddCommGroup W] [Module F W]
    [Fintype W] (r : ℕ) : Finset (Fin r → W) := by
  classical
  exact Finset.univ.filter fun v ↦ LinearIndependent F v

private lemma card_indepTuples (W : Type*) [AddCommGroup W] [Module F W]
    [Fintype W] (r : ℕ) :
    (indepTuples (F := F) W r).card =
      ∏ j ∈ Finset.range r, (Fintype.card F ^ Module.finrank F W - Fintype.card F ^ j) := by
  classical
  rw [indepTuples, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_linearIndependent_fin]

omit [Fintype F] in
private lemma mem_indepTuples_iff {W : Type*} [AddCommGroup W] [Module F W]
    [Fintype W] {r : ℕ} {v : Fin r → W} :
    v ∈ indepTuples (F := F) W r ↔ LinearIndependent F v := by
  classical
  simp [indepTuples]

private lemma telescoping_pow_prod {q k r : ℕ} (hq : 1 ≤ q) (hrk : r ≤ k) :
    (q ^ k - 1) * ∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j) =
      (q ^ (k - r) - 1) * ∏ j ∈ Finset.range r, (q ^ k - q ^ j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := ih (Nat.le_of_succ_le hrk)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      (q ^ k - 1) * ((∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j)) * (q ^ (k - 1) - q ^ r))
        = ((q ^ k - 1) * ∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j)) * (q ^ (k - 1) - q ^ r) := by
          ring
      _ = (q ^ (k - r) - 1) * (∏ j ∈ Finset.range r, (q ^ k - q ^ j)) * (q ^ (k - 1) - q ^ r) := by
          rw [hstep]
      _ = ((q ^ (k - r) - 1) * (q ^ (k - 1) - q ^ r)) * ∏ j ∈ Finset.range r, (q ^ k - q ^ j) := by
          ring
      _ = ((q ^ (k - (r + 1)) - 1) * (q ^ k - q ^ r)) * ∏ j ∈ Finset.range r, (q ^ k - q ^ j) := by
          congr 1
          set m := k - (r + 1)
          have hk_eq : k = m + r + 1 := by omega
          have hk1_eq : k - 1 = m + r := by omega
          have hkr_eq : k - r = m + 1 := by omega
          rw [hk1_eq, hkr_eq]
          conv_rhs => rw [hk_eq]
          have hkr1 : 1 ≤ q ^ (m + 1) := Nat.one_le_pow _ _ hq
          have hkr2 : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq
          have hrk1 : q ^ r ≤ q ^ (m + r) := Nat.pow_le_pow_right hq (by omega)
          have hrk2 : q ^ r ≤ q ^ (m + r + 1) := Nat.pow_le_pow_right hq (by omega)
          zify [hkr1, hkr2, hrk1, hrk2]
          simp only [pow_add, pow_one]
          ring
      _ = (q ^ (k - (r + 1)) - 1) *
          ((∏ j ∈ Finset.range r, (q ^ k - q ^ j)) * (q ^ k - q ^ r)) := by
          ring

omit [Fintype F] in
private lemma finrank_ker_coordProj [Finite ι] (C : LinearCode F ι) {i : ι}
    (hi : i ∈ subcodeSupport C) :
    Module.finrank F (LinearMap.ker ((LinearMap.proj (R := F) i).comp C.subtype)) =
      Module.finrank F C - 1 := by
  obtain ⟨x, hxC, hxi⟩ := mem_subcodeSupport.mp hi
  let φ : C →ₗ[F] F := (LinearMap.proj (R := F) i).comp C.subtype
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine ⟨(a * (x i)⁻¹) • ⟨x, hxC⟩, ?_⟩
    simp [φ, mul_assoc, inv_mul_cancel₀ hxi]
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self] at hdim
  dsimp only [φ] at hdim
  omega

private lemma card_linearIndependent_submodule {W : Type*} [AddCommGroup W] [Module F W]
    [Finite W] (H : Submodule F W) (r : ℕ) :
    Nat.card {v : Fin r → W // LinearIndependent F v ∧ ∀ j : Fin r, v j ∈ H} =
      ∏ j ∈ Finset.range r, (Fintype.card F ^ Module.finrank F H - Fintype.card F ^ j) := by
  let _ : Fintype H := Fintype.ofFinite H
  let e : {w : Fin r → H // LinearIndependent F w} ≃
      {v : Fin r → W // LinearIndependent F v ∧ ∀ j : Fin r, v j ∈ H} :=
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨H.subtype ∘ w, ⟨hw.map' H.subtype (Submodule.ker_subtype H), fun j ↦ (w j).property⟩⟩
      invFun := fun ⟨v, hli, hvan⟩ ↦
        ⟨fun j ↦ ⟨v j, hvan j⟩, LinearIndependent.of_comp H.subtype hli⟩
      left_inv := fun ⟨w, hw⟩ ↦ by ext j; rfl
      right_inv := fun ⟨v, hli, hvan⟩ ↦ by ext j; rfl }
  rw [← Nat.card_congr e, card_linearIndependent_fin]

private lemma card_linearIndependent_coordVanish [Finite ι] (C : LinearCode F ι)
    (r : ℕ) {i : ι} (hi : i ∈ subcodeSupport C) :
    Nat.card {v : Fin r → C // LinearIndependent F v ∧ ∀ j : Fin r, (v j : ι → F) i = 0} =
      ∏ j ∈ Finset.range r, (Fintype.card F ^ (Module.finrank F C - 1) - Fintype.card F ^ j) := by
  let H : Submodule F C := LinearMap.ker ((LinearMap.proj (R := F) i).comp C.subtype)
  have heq : {v : Fin r → C // LinearIndependent F v ∧ ∀ j : Fin r, (v j : ι → F) i = 0} =
      {v : Fin r → C // LinearIndependent F v ∧ ∀ j : Fin r, v j ∈ H} := rfl
  rw [heq, card_linearIndependent_submodule H r, finrank_ker_coordProj C hi]

/-- **Sharpened Tsfasman–Vlăduț generalized Plotkin bound (division-free)**: for every linear code
`C : LinearCode F ι` over a finite field `F` on a finite coordinate set `ι` and every
`r ≤ Module.finrank F C`,
`generalizedHammingWeight C r * (Fintype.card F ^ Module.finrank F C - 1) ≤
  (subcodeSupport C).ncard * (Fintype.card F ^ Module.finrank F C -
    Fintype.card F ^ (Module.finrank F C - r))`. -/
theorem generalizedHammingWeight_mul_pow_sub_one_le_ncard [Finite ι]
    {C : LinearCode F ι} {r : ℕ} (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r * (Fintype.card F ^ Module.finrank F C - 1) ≤
      (subcodeSupport C).ncard *
        (Fintype.card F ^ Module.finrank F C - Fintype.card F ^ (Module.finrank F C - r)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  rcases Nat.eq_zero_or_pos r with rfl | _hr1
  · simp
  let _ : Fintype C := Fintype.ofFinite C
  let k := Module.finrank F C
  let q := Fintype.card F
  let S := indepTuples (F := F) C r
  have hq : 1 < q := Fintype.one_lt_card
  have hS_pos : 0 < S.card := by
    rw [card_indepTuples]
    refine Finset.prod_pos fun j hj ↦ Nat.sub_pos_of_lt ?_
    exact Nat.pow_lt_pow_right hq ((Finset.mem_range.mp hj).trans_le hr)
  let supp : (Fin r → C) → Finset ι := fun v ↦
    (subcodeSupport ((Submodule.span F (Set.range v)).map C.subtype)).toFinset
  have hlower : S.card * generalizedHammingWeight C r ≤ ∑ v ∈ S, (supp v).card := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum S _ (generalizedHammingWeight C r) fun v hv ↦ ?_
    let D : LinearCode F ι := (Submodule.span F (Set.range v)).map C.subtype
    have hDC : D ≤ C := Submodule.map_subtype_le C _
    have hDr : Module.finrank F D = r := by
      rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card (mem_indepTuples_iff.mp hv),
        Fintype.card_fin]
    have hle := TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC hDr
    rwa [Set.ncard_eq_toFinset_card' (subcodeSupport D)] at hle
  have hsum_eq : ∑ v ∈ S, (supp v).card =
      ∑ i ∈ (subcodeSupport C).toFinset, (S.filter fun v ↦ i ∈ supp v).card := by
    have hterm (v : Fin r → C) :
        (supp v).card =
          ∑ i ∈ (subcodeSupport C).toFinset, if i ∈ supp v then 1 else 0 := by
      have hsub : supp v ⊆ (subcodeSupport C).toFinset :=
        Set.toFinset_subset_toFinset.mpr (subcodeSupport_mono (Submodule.map_subtype_le C _))
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  have hfiber (i : ι) (hi : i ∈ (subcodeSupport C).toFinset) :
      (S.filter fun v ↦ i ∈ supp v).card =
        S.card - ∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun v ↦ i ∈ supp v)
    have hi' : i ∈ subcodeSupport C := Set.mem_toFinset.mp hi
    let H : Submodule F C := LinearMap.ker ((LinearMap.proj (R := F) i).comp C.subtype)
    have hnot_iff (v : Fin r → C) :
        i ∉ supp v ↔ ∀ j : Fin r, (v j : ι → F) i = 0 := by
      simp only [supp, Set.mem_toFinset, mem_subcodeSupport]
      push Not
      constructor
      · intro h j
        exact h (v j : ι → F) ⟨v j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
      · rintro hv _ ⟨u, hu, rfl⟩
        have hspan : Submodule.span F (Set.range v) ≤ H :=
          Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact LinearMap.mem_ker.mpr (hv j))
        exact LinearMap.mem_ker.mp (hspan hu)
    let e : (S.filter fun v ↦ ¬ (i ∈ supp v)) ≃
        {v : Fin r → C // LinearIndependent F v ∧ ∀ j : Fin r, (v j : ι → F) i = 0} :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨v, mem_indepTuples_iff.mp (Finset.mem_filter.mp hv).1,
            (hnot_iff v).mp (Finset.mem_filter.mp hv).2⟩
        invFun := fun ⟨v, hvli, hvan⟩ ↦
          ⟨v, Finset.mem_filter.mpr ⟨mem_indepTuples_iff.mpr hvli, (hnot_iff v).mpr hvan⟩⟩
        left_inv := fun ⟨v, hv⟩ ↦ rfl
        right_inv := fun ⟨v, hvli, hvan⟩ ↦ rfl }
    have hnot_card : (S.filter fun v ↦ ¬ (i ∈ supp v)).card =
        ∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j) := by
      rw [← Fintype.card_coe, Fintype.card_congr e, ← Nat.card_eq_fintype_card,
        card_linearIndependent_coordVanish C r hi']
    rw [hnot_card] at hpart
    omega
  have hupper : ∑ v ∈ S, (supp v).card =
      (subcodeSupport C).ncard * (S.card - ∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j)) := by
    rw [hsum_eq, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card' (subcodeSupport C)]
  rw [hupper] at hlower
  have hmul := Nat.mul_le_mul_left (q ^ k - 1) hlower
  have htele := telescoping_pow_prod (q := q) (k := k) (r := r) hq.le hr
  rw [← card_indepTuples (F := F) C r] at htele
  have hdiff : (q ^ k - 1) * (S.card - ∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j)) =
      (q ^ k - q ^ (k - r)) * S.card := by
    rw [Nat.mul_sub, htele, ← Nat.sub_mul]
    congr 1
    have h1 : 1 ≤ q ^ (k - r) := Nat.one_le_pow _ _ hq.le
    have h2 : q ^ (k - r) ≤ q ^ k := Nat.pow_le_pow_right hq.le (Nat.sub_le k r)
    omega
  have hfinal : S.card * (generalizedHammingWeight C r * (q ^ k - 1)) ≤
      S.card * ((subcodeSupport C).ncard * (q ^ k - q ^ (k - r))) := by
    calc
      S.card * (generalizedHammingWeight C r * (q ^ k - 1))
        = (q ^ k - 1) * (S.card * generalizedHammingWeight C r) := by ring
      _ ≤ (q ^ k - 1) * ((subcodeSupport C).ncard *
          (S.card - ∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j))) := hmul
      _ = (subcodeSupport C).ncard *
          ((q ^ k - 1) * (S.card - ∏ j ∈ Finset.range r, (q ^ (k - 1) - q ^ j))) := by ring
      _ = (subcodeSupport C).ncard * ((q ^ k - q ^ (k - r)) * S.card) := by rw [hdiff]
      _ = S.card * ((subcodeSupport C).ncard * (q ^ k - q ^ (k - r))) := by ring
  exact Nat.le_of_mul_le_mul_left hfinal hS_pos

/-- **Tsfasman–Vlăduț generalized Plotkin bound (division-free)**: for every linear code
`C : LinearCode F ι` over a finite field `F` and every `r ≤ Module.finrank F C`,
`generalizedHammingWeight C r * (Fintype.card F ^ Module.finrank F C - 1) ≤
  Fintype.card ι * (Fintype.card F ^ Module.finrank F C -
    Fintype.card F ^ (Module.finrank F C - r))`. -/
theorem generalizedHammingWeight_mul_pow_sub_one_le [Fintype ι]
    {C : LinearCode F ι} {r : ℕ} (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r * (Fintype.card F ^ Module.finrank F C - 1) ≤
      Fintype.card ι *
        (Fintype.card F ^ Module.finrank F C - Fintype.card F ^ (Module.finrank F C - r)) :=
  (generalizedHammingWeight_mul_pow_sub_one_le_ncard hr).trans
    (Nat.mul_le_mul_right _ (ncard_subcodeSupport_le_card C))

/-- **Tsfasman–Vlăduț generalized Plotkin bound (floor-division form)**: for every linear code
`C : LinearCode F ι` over a finite field `F` and every `r ≤ Module.finrank F C`,
`generalizedHammingWeight C r ≤ (Fintype.card ι * (Fintype.card F ^ Module.finrank F C -
  Fintype.card F ^ (Module.finrank F C - r))) / (Fintype.card F ^ Module.finrank F C - 1)`.
When `Module.finrank F C = 0` (so `r = 0`), both sides equal `0`; when `1 ≤ Module.finrank F C`,
the denominator `Fintype.card F ^ Module.finrank F C - 1` is strictly positive. -/
theorem generalizedHammingWeight_le_div_pow_sub_one [Fintype ι]
    {C : LinearCode F ι} {r : ℕ} (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r ≤
      (Fintype.card ι *
        (Fintype.card F ^ Module.finrank F C - Fintype.card F ^ (Module.finrank F C - r))) /
        (Fintype.card F ^ Module.finrank F C - 1) := by
  rcases Nat.eq_zero_or_pos (Module.finrank F C) with hk0 | hk1
  · have hr0 : r = 0 := by omega
    subst hr0
    simp
  · have hden : 0 < Fintype.card F ^ Module.finrank F C - 1 := by
      have h1 : 1 < Fintype.card F ^ Module.finrank F C :=
        one_lt_pow₀ Fintype.one_lt_card (by omega)
      omega
    exact (Nat.le_div_iff_mul_le hden).mpr (generalizedHammingWeight_mul_pow_sub_one_le hr)

private lemma pow_sub_pow_sub_eq {q k r : ℕ} (hq : 1 ≤ q) (hr : r ≤ k) :
    q ^ k - q ^ (k - r) = (q ^ r - 1) * q ^ (k - r) := by
  have h1 : q ^ (k - r) ≤ q ^ k := Nat.pow_le_pow_right hq (Nat.sub_le k r)
  have h2 : 1 ≤ q ^ r := Nat.one_le_pow _ _ hq
  have hk : ((q : ℤ) ^ k) = ((q : ℤ) ^ r) * ((q : ℤ) ^ (k - r)) := by
    exact_mod_cast (show q ^ k = q ^ r * q ^ (k - r) by rw [← pow_add, Nat.add_sub_of_le hr])
  zify [h1, h2]
  rw [hk]
  ring

/-- **Tsfasman–Vlăduț generalized Plotkin bound (factored numerator form)**: for every linear code
`C : LinearCode F ι` over a finite field `F` and every `r ≤ Module.finrank F C`,
`generalizedHammingWeight C r ≤ (Fintype.card ι * (Fintype.card F ^ r - 1) *
  Fintype.card F ^ (Module.finrank F C - r)) / (Fintype.card F ^ Module.finrank F C - 1)`.
When `Module.finrank F C = 0` (so `r = 0`), both sides equal `0`; when `1 ≤ Module.finrank F C`,
the denominator `Fintype.card F ^ Module.finrank F C - 1` is strictly positive. -/
theorem generalizedHammingWeight_le_plotkin [Fintype ι]
    {C : LinearCode F ι} {r : ℕ} (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r ≤
      (Fintype.card ι * (Fintype.card F ^ r - 1) *
        Fintype.card F ^ (Module.finrank F C - r)) /
        (Fintype.card F ^ Module.finrank F C - 1) := by
  have hpow := pow_sub_pow_sub_eq (q := Fintype.card F) (k := Module.finrank F C) (r := r)
    Fintype.card_pos hr
  have hdiv := generalizedHammingWeight_le_div_pow_sub_one hr
  rwa [hpow, ← mul_assoc] at hdiv

end GeneralizedPlotkin

section Witnesses

/-- Concrete witness: the $[3, 2, 2]_2$ binary single-parity-check code
`singleParityCheckCode (ZMod 2) (Fin 3)` has first generalized Hamming weight `d_1 = 2`. -/
theorem generalizedHammingWeight_singleParityCheckCode_fin_three_one :
    generalizedHammingWeight (singleParityCheckCode (ZMod 2) (Fin 3)) 1 = 2 := by
  rw [generalizedHammingWeight_one, hammingMinDist_singleParityCheckCode (by simp)]

/-- Concrete witness: the $[3, 2, 2]_2$ binary single-parity-check code
`singleParityCheckCode (ZMod 2) (Fin 3)` has second generalized Hamming weight `d_2 = 3`. -/
theorem generalizedHammingWeight_singleParityCheckCode_fin_three_two :
    generalizedHammingWeight (singleParityCheckCode (ZMod 2) (Fin 3)) 2 = 3 := by
  have hmds : IsMDS (singleParityCheckCode (ZMod 2) (Fin 3)) :=
    isMDS_singleParityCheckCode (by simp)
  have hdim : Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 := by
    simp
  rw [generalizedHammingWeight_eq_of_isMDS hmds (by omega) (by omega), hdim, Fintype.card_fin]

/-- Sharpness witness: `singleParityCheckCode (ZMod 2) (Fin 3)` attains the Tsfasman–Vlăduț
generalized Plotkin bound with exact equality at both `r = 1` and `r = 2`. -/
theorem generalizedHammingWeight_singleParityCheckCode_fin_three_plotkin_eq :
    (generalizedHammingWeight (singleParityCheckCode (ZMod 2) (Fin 3)) 1 =
      (Fintype.card (Fin 3) * (Fintype.card (ZMod 2) ^ 1 - 1) *
        Fintype.card (ZMod 2) ^
          (Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) - 1)) /
        (Fintype.card (ZMod 2) ^
          Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) - 1)) ∧
    (generalizedHammingWeight (singleParityCheckCode (ZMod 2) (Fin 3)) 2 =
      (Fintype.card (Fin 3) * (Fintype.card (ZMod 2) ^ 2 - 1) *
        Fintype.card (ZMod 2) ^
          (Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) - 2)) /
        (Fintype.card (ZMod 2) ^
          Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) - 1)) := by
  have hdim : Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 := by
    simp
  refine ⟨?_, ?_⟩
  · rw [generalizedHammingWeight_singleParityCheckCode_fin_three_one, hdim]
    simp [Fintype.card_fin, ZMod.card]
  · rw [generalizedHammingWeight_singleParityCheckCode_fin_three_two, hdim]
    simp [Fintype.card_fin, ZMod.card]

/-- Concrete witness: the $[3, 1, 3]_2$ binary repetition code `repetitionCode (ZMod 2) (Fin 3)`
has first generalized Hamming weight `d_1 = 3`. -/
theorem generalizedHammingWeight_repetitionCode_fin_three_one :
    generalizedHammingWeight (repetitionCode (ZMod 2) (Fin 3)) 1 = 3 := by
  rw [generalizedHammingWeight_one, hammingMinDist_repetitionCode, Fintype.card_fin]

/-- Non-tautology witness: there exists a full-support $2$-dimensional binary linear code of
length `3` whose first generalized Hamming weight is strictly smaller than both the generalized
Singleton bound and the Tsfasman–Vlăduț Plotkin bound. -/
theorem exists_fullSupport_generalizedHammingWeight_lt_plotkin :
    ∃ C : LinearCode (ZMod 2) (Fin 3),
      subcodeSupport C = Set.univ ∧
      Module.finrank (ZMod 2) C = 2 ∧
      generalizedHammingWeight C 1 <
        Fintype.card (Fin 3) - Module.finrank (ZMod 2) C + 1 ∧
      generalizedHammingWeight C 1 <
        (Fintype.card (Fin 3) * (Fintype.card (ZMod 2) ^ 1 - 1) *
          Fintype.card (ZMod 2) ^ (Module.finrank (ZMod 2) C - 1)) /
          (Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) C - 1) := by
  let x₀ : Fin 3 → ZMod 2 := Pi.single 0 1
  let x₁ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  let C : LinearCode (ZMod 2) (Fin 3) := Submodule.span (ZMod 2) {x₀, x₁}
  have hx₀ : x₀ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [x₀] at this
  have hli : LinearIndependent (ZMod 2) ![x₀, x₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, x₀, x₁] at h0 h1
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hrange : Set.range ![x₀, x₁] = {x₀, x₁} := by
    ext y
    simp [or_comm]
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    have hCeq : Submodule.span (ZMod 2) (Set.range ![x₀, x₁]) = C := by rw [hrange]
    rw [← hCeq, finrank_span_eq_card hli, Fintype.card_fin]
  have hsupp : subcodeSupport C = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro i
    fin_cases i
    · exact mem_subcodeSupport.mpr
        ⟨x₀, Submodule.subset_span (Set.mem_insert x₀ _), by simp [x₀]⟩
    · exact mem_subcodeSupport.mpr
        ⟨x₁, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), by simp [x₁]⟩
    · exact mem_subcodeSupport.mpr
        ⟨x₁, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), by simp [x₁]⟩
  have hd1 : generalizedHammingWeight C 1 ≤ 1 := by
    let D : LinearCode (ZMod 2) (Fin 3) := Submodule.span (ZMod 2) {x₀}
    have hDC : D ≤ C := Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    have hDr : Module.finrank (ZMod 2) D = 1 := finrank_span_singleton hx₀
    have hDsupp : (subcodeSupport D).ncard = 1 := by
      have heq : subcodeSupport D = {0} := by
        rw [subcodeSupport_span_singleton]
        ext j
        simp [x₀]
      rw [heq, Set.ncard_singleton]
    calc
      generalizedHammingWeight C 1 ≤ (subcodeSupport D).ncard :=
        TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC hDr
      _ = 1 := hDsupp
  refine ⟨C, hsupp, hdim, ?_, ?_⟩
  · rw [hdim, Fintype.card_fin]
    omega
  · rw [hdim, Fintype.card_fin, ZMod.card]
    norm_num at hd1 ⊢
    omega

end Witnesses

end PaperLib.InformationTheory.GeneralizedHammingWeight

