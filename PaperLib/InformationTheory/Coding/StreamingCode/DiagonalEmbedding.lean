module

public import PaperLib.InformationTheory.Coding.StreamingCode.Basic
public import PaperLib.InformationTheory.Coding.StreamingCode.Superregular

/-!
# Diagonal Embedding and Scalar Erasure-Recovery Sufficiency for Streaming Codes

This module connects packet-level `(a, b, τ)` streaming codes over a field `F` to scalar linear
block codes via Martinian–Trott diagonal embedding and proves the Krishnan–Shukla–Kumar scalar
erasure-recovery sufficiency theorem:

1. **Coordinate and subset recoverability**: `PaperLib.InformationTheory.IsCoordRecoverableFrom`
   and `PaperLib.InformationTheory.IsSubsetRecoverableFromCompl`, their linear kernel criteria, and
   equivalence with `TauCeti.shorten C A = ⊥`.
2. **Parity-check and dual-codeword criteria**: for `H.checkedBy`, the three-way `List.TFAE`
   equivalence (`PaperLib.InformationTheory.isCoordRecoverableFrom_checkedBy_tfae`) between
   coordinate recoverability, column non-membership in the complementary erased column span, and
   dual-codeword (`y ᵥ* H`) existence, plus column linear-independence and minor determinant
   criteria for subset recoverability.
3. **Scalar recovery properties B1, R1, B2, and R2**:
   `PaperLib.InformationTheory.IsScalarRecoveryB1`,
   `PaperLib.InformationTheory.IsScalarRecoveryR1`,
   `PaperLib.InformationTheory.IsScalarRecoveryB2`,
   `PaperLib.InformationTheory.IsScalarRecoveryR2`, and
   `PaperLib.InformationTheory.IsScalarStreamingRecoverable`, with exact-size (`A.ncard = a`)
   equivalences when `a ≤ τ` and `n = τ + 1 + (b - a)`.
4. **Unique systematic scalar encoding from B2**: rank–nullity bound
   `PaperLib.InformationTheory.sub_le_finrank_checkedBy`, information-set certification
   `TauCeti.IsInformationSet C {i : Fin n | i.1 < k}`, coordinate isomorphism
   `PaperLib.InformationTheory.firstCoordsLinearEquiv`, `Module.finrank F C = k`, and the unique
   systematic encoder `PaperLib.InformationTheory.systematicScalarEncoder`.
5. **Diagonal embedding and Krishnan–Shukla–Kumar sufficiency**:
   `PaperLib.InformationTheory.diagonalMsg`, `PaperLib.InformationTheory.diagonalMsgLinearMap`,
   `PaperLib.InformationTheory.diagonalCodeword`, and `PaperLib.InformationTheory.diagonalEmbed`,
   proving causality, systematicity, diagonal codeword structure, and rate-optimal `(a, b, τ)`
   streaming recoverability.
6. **Equal burst-and-random regime `a = b` and `(1, 2, 2)` witness**: explicit rate-optimal
   `(a, a, τ)` streaming codes over any field `F` with `(τ : ENat) ≤ ENat.card F`
   (`PaperLib.InformationTheory.exists_explicit_rateOptimalStreamingCode_eq_burst_of_le_enatCard`,
   and `PaperLib.InformationTheory.exists_explicit_rateOptimalStreamingCode_eq_burst` for
   `[Finite F]`), and the concrete `[4, 2]` parity-check code
   `PaperLib.InformationTheory.oneTwoTwoParityCheck` achieving rate `1 / 2` over every field `F`
   while separating `IsScalarStreamingRecoverable` from MDS codes.

## Main declarations

* `PaperLib.InformationTheory.IsCoordRecoverableFrom`,
  `PaperLib.InformationTheory.isCoordRecoverableFrom_iff_ker`,
  `PaperLib.InformationTheory.IsSubsetRecoverableFromCompl`,
  `PaperLib.InformationTheory.isSubsetRecoverableFromCompl_iff_ker`,
  `PaperLib.InformationTheory.isSubsetRecoverableFromCompl_iff_shorten_eq_bot`.
* `PaperLib.InformationTheory.isCoordRecoverableFrom_checkedBy_tfae`,
  `PaperLib.InformationTheory.isCoordRecoverableFrom_checkedBy_iff_col_notMem_span`,
  `PaperLib.InformationTheory.isCoordRecoverableFrom_checkedBy_iff_exists_vecMul`,
  `PaperLib.InformationTheory.isCoordRecoverableFrom_checkedBy_of_exists_vecMul`,
  `PaperLib.InformationTheory.isCoordRecoverableFrom_checkedBy_of_col_notMem_span`,
  `PaperLib.InformationTheory.isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col`,
  `PaperLib.InformationTheory.isSubsetRecoverableFromCompl_checkedBy_range_iff_det_ne_zero`,
  `PaperLib.InformationTheory.isSubsetRecoverableFromCompl_checkedBy_Ico_of_det_ne_zero`.
* `PaperLib.InformationTheory.IsScalarRecoveryB1`,
  `PaperLib.InformationTheory.IsScalarRecoveryR1`,
  `PaperLib.InformationTheory.IsScalarRecoveryB2`,
  `PaperLib.InformationTheory.IsScalarRecoveryR2`,
  `PaperLib.InformationTheory.IsScalarStreamingRecoverable`,
  `PaperLib.InformationTheory.isScalarRecoveryR1_iff_ncard_eq`,
  `PaperLib.InformationTheory.isScalarRecoveryR2_iff_ncard_eq`.
* `PaperLib.InformationTheory.sub_le_finrank_checkedBy`,
  `PaperLib.InformationTheory.firstCoordsLinearEquiv`,
  `PaperLib.InformationTheory.systematicScalarEncoder`,
  `PaperLib.InformationTheory.eq_systematicScalarEncoder_of_mem_of_castLE`.
* `PaperLib.InformationTheory.diagonalMsg`, `PaperLib.InformationTheory.diagonalMsgLinearMap`,
  `PaperLib.InformationTheory.diagonalCodeword`, `PaperLib.InformationTheory.diagonalEmbed`,
  `PaperLib.InformationTheory.isCausalPacketEncoder_diagonalEmbed`,
  `PaperLib.InformationTheory.isSystematicPacketEncoder_diagonalEmbed`,
  `PaperLib.InformationTheory.isStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable`,
  `isRateOptimalStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable`
  (in `PaperLib.InformationTheory`),
  `PaperLib.InformationTheory.checkedByStreamingEncoder`,
  `PaperLib.InformationTheory.isRateOptimalStreamingCode_checkedByStreamingEncoder`,
  `PaperLib.InformationTheory.exists_rateOptimalStreamingCode_of_checkedBy`.
* `PaperLib.InformationTheory.eqBurstParityCheck`,
  `PaperLib.InformationTheory.eqBurstStreamingEncoder`,
  `PaperLib.InformationTheory.exists_explicit_rateOptimalStreamingCode_eq_burst_of_le_enatCard`,
  `PaperLib.InformationTheory.exists_explicit_rateOptimalStreamingCode_eq_burst`,
  `PaperLib.InformationTheory.oneTwoTwoParityCheck`,
  `PaperLib.InformationTheory.oneTwoTwoScalarEncoder`,
  `PaperLib.InformationTheory.oneTwoTwoStreamingEncoder`,
  `PaperLib.InformationTheory.oneTwoTwoStreamingEncoder_apply`,
  `PaperLib.InformationTheory.isScalarStreamingRecoverable_oneTwoTwoParityCheck`,
  `PaperLib.InformationTheory.isRateOptimalStreamingCode_oneTwoTwoStreamingEncoder`,
  `PaperLib.InformationTheory.not_isSubsetRecoverableFromCompl_oneTwoTwoParityCheck_zero_two`.

## References

* Myna Vajha, Vinayak Ramkumar, M. Nikhil Krishnan, P. Vijay Kumar, *Explicit Rate-Optimal
  Streaming Codes with Smaller Field Size*, arXiv:2105.04432 (2021) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace PaperLib.InformationTheory

/-! ### 1. Coordinate and subset recoverability in linear block codes -/

section CoordSubsetRecoverable

variable {F ι : Type*} [Field F]

/-- Coordinate `j : ι` is recoverable from `S : Set ι` in `C` if any two codewords in `C` agreeing
on `S` also agree at `j`. -/
def IsCoordRecoverableFrom (C : TauCeti.LinearCode F ι) (j : ι) (S : Set ι) : Prop :=
  ∀ ⦃c₁ c₂ : ι → F⦄, c₁ ∈ C → c₂ ∈ C → (∀ i ∈ S, c₁ i = c₂ i) → c₁ j = c₂ j

/-- Explicit unfolding equation for `IsCoordRecoverableFrom`. -/
theorem isCoordRecoverableFrom_def (C : TauCeti.LinearCode F ι) (j : ι) (S : Set ι) :
    IsCoordRecoverableFrom C j S =
      ∀ ⦃c₁ c₂ : ι → F⦄, c₁ ∈ C → c₂ ∈ C → (∀ i ∈ S, c₁ i = c₂ i) → c₁ j = c₂ j := by rfl

/-- Linear kernel characterization of `IsCoordRecoverableFrom`. -/
theorem isCoordRecoverableFrom_iff_ker {C : TauCeti.LinearCode F ι} {j : ι} {S : Set ι} :
    IsCoordRecoverableFrom C j S ↔ ∀ ⦃c : ι → F⦄, c ∈ C → (∀ i ∈ S, c i = 0) → c j = 0 := by
  refine ⟨fun h c hc hcS ↦ by simpa using h hc C.zero_mem fun i hi ↦ by simp [hcS i hi], ?_⟩
  intro hker c₁ c₂ hc₁ hc₂ hS
  exact sub_eq_zero.mp (hker (C.sub_mem hc₁ hc₂) fun i hi ↦ by simp [hS i hi])

/-- Kernel elimination rule for `IsCoordRecoverableFrom`. -/
theorem IsCoordRecoverableFrom.eq_zero {C : TauCeti.LinearCode F ι} {j : ι} {S : Set ι}
    (h : IsCoordRecoverableFrom C j S) {c : ι → F} (hc : c ∈ C) (hS : ∀ i ∈ S, c i = 0) :
    c j = 0 :=
  isCoordRecoverableFrom_iff_ker.mp h hc hS

/-- Monotonicity of `IsCoordRecoverableFrom` in the observed set `S`. -/
theorem IsCoordRecoverableFrom.mono {C : TauCeti.LinearCode F ι} {j : ι} {S S' : Set ι}
    (h : IsCoordRecoverableFrom C j S) (hsub : S ⊆ S') : IsCoordRecoverableFrom C j S' :=
  fun _ _ hc₁ hc₂ hS' ↦ h hc₁ hc₂ fun i hi ↦ hS' i (hsub hi)

/-- Antitonicity of `IsCoordRecoverableFrom` under subcode inclusion `C' ≤ C`. -/
theorem IsCoordRecoverableFrom.anti_code {C' C : TauCeti.LinearCode F ι} {j : ι} {S : Set ι}
    (h : IsCoordRecoverableFrom C j S) (hle : C' ≤ C) : IsCoordRecoverableFrom C' j S :=
  fun _ _ hc₁ hc₂ hS ↦ h (hle hc₁) (hle hc₂) hS

/-- Every coordinate `j ∈ S` is tautologically recoverable from `S`. -/
theorem isCoordRecoverableFrom_of_mem (C : TauCeti.LinearCode F ι) {j : ι} {S : Set ι}
    (hj : j ∈ S) : IsCoordRecoverableFrom C j S :=
  fun _ _ _ _ hS ↦ hS j hj

@[simp]
theorem isCoordRecoverableFrom_bot (j : ι) (S : Set ι) :
    IsCoordRecoverableFrom (⊥ : TauCeti.LinearCode F ι) j S := by
  rw [isCoordRecoverableFrom_iff_ker]; rintro c rfl _; rfl

/-- Subset `A : Set ι` is recoverable from its complement `Aᶜ` in `C` if every `j ∈ A` is
recoverable from `Aᶜ` in `C`. -/
def IsSubsetRecoverableFromCompl (C : TauCeti.LinearCode F ι) (A : Set ι) : Prop :=
  ∀ j ∈ A, IsCoordRecoverableFrom C j Aᶜ

/-- Explicit unfolding equation for `IsSubsetRecoverableFromCompl`. -/
theorem isSubsetRecoverableFromCompl_def (C : TauCeti.LinearCode F ι) (A : Set ι) :
    IsSubsetRecoverableFromCompl C A = ∀ j ∈ A, IsCoordRecoverableFrom C j Aᶜ := by rfl

/-- Linear kernel characterization of `IsSubsetRecoverableFromCompl`. -/
theorem isSubsetRecoverableFromCompl_iff_ker {C : TauCeti.LinearCode F ι} {A : Set ι} :
    IsSubsetRecoverableFromCompl C A ↔
      ∀ ⦃c : ι → F⦄, c ∈ C → (∀ i, i ∉ A → c i = 0) → c = 0 := by
  constructor
  · intro h c hc hcompl; ext j
    by_cases hj : j ∈ A
    · exact (h j hj).eq_zero hc fun i hi ↦ hcompl i hi
    · exact hcompl j hj
  · intro hker j _; rw [isCoordRecoverableFrom_iff_ker]
    intro c hc hcompl; rw [hker hc fun i hi ↦ hcompl i hi, Pi.zero_apply]

/-- Kernel elimination rule for `IsSubsetRecoverableFromCompl`. -/
theorem IsSubsetRecoverableFromCompl.eq_zero {C : TauCeti.LinearCode F ι} {A : Set ι}
    (h : IsSubsetRecoverableFromCompl C A) {c : ι → F} (hc : c ∈ C)
    (hcompl : ∀ i, i ∉ A → c i = 0) : c = 0 :=
  isSubsetRecoverableFromCompl_iff_ker.mp h hc hcompl

/-- Equivalence between `IsSubsetRecoverableFromCompl C A` and `TauCeti.shorten C A = ⊥`. -/
theorem isSubsetRecoverableFromCompl_iff_shorten_eq_bot {C : TauCeti.LinearCode F ι} {A : Set ι} :
    IsSubsetRecoverableFromCompl C A ↔ TauCeti.shorten C A = ⊥ := by
  rw [isSubsetRecoverableFromCompl_iff_ker, Submodule.eq_bot_iff]
  constructor
  · intro hker y hy
    obtain ⟨c, hc, hcompl, hcy⟩ := TauCeti.mem_shorten.mp hy
    have hc0 : c = 0 := hker hc hcompl
    ext j; simpa [hc0] using (hcy j).symm
  · intro hbot c hc hcompl
    have hy0 : (fun j : A ↦ c j) = 0 :=
      hbot _ (TauCeti.mem_shorten.mpr ⟨c, hc, hcompl, fun _ ↦ rfl⟩)
    ext i; by_cases hi : i ∈ A
    · exact congr_fun hy0 ⟨i, hi⟩
    · exact hcompl i hi

/-- Hereditary closure (antitonicity) of `IsSubsetRecoverableFromCompl` under `A' ⊆ A`. -/
theorem IsSubsetRecoverableFromCompl.anti {C : TauCeti.LinearCode F ι} {A' A : Set ι}
    (h : IsSubsetRecoverableFromCompl C A) (hsub : A' ⊆ A) :
    IsSubsetRecoverableFromCompl C A' :=
  fun j hj ↦ (h j (hsub hj)).mono (Set.compl_subset_compl.mpr hsub)

/-- The empty subset `∅` is vacuously recoverable from its complement in any linear code `C`. -/
@[simp]
theorem isSubsetRecoverableFromCompl_empty (C : TauCeti.LinearCode F ι) :
    IsSubsetRecoverableFromCompl C ∅ := fun _ hj ↦ hj.elim

@[simp]
theorem isSubsetRecoverableFromCompl_bot (A : Set ι) :
    IsSubsetRecoverableFromCompl (⊥ : TauCeti.LinearCode F ι) A :=
  fun j _ ↦ isCoordRecoverableFrom_bot j Aᶜ

end CoordSubsetRecoverable

/-! ### 2. Parity-check and dual-codeword criteria for recoverability -/

section ParityCheckRecoverability

private lemma mulVec_eq_sum_col {F ι ρ : Type*} [CommSemiring F] [Fintype ι]
    (H : Matrix ρ ι F) (c : ι → F) : H *ᵥ c = ∑ i, c i • H.col i := by
  ext r; simp [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm]

/-- Unconditional dual-codeword criterion for coordinate recoverability in `H.checkedBy`. -/
theorem isCoordRecoverableFrom_checkedBy_of_exists_vecMul {F ι ρ : Type*} [Field F]
    [Fintype ι] [Fintype ρ] {H : Matrix ρ ι F} {j : ι} {S : Set ι}
    (h : ∃ y : ρ → F, (y ᵥ* H) j ≠ 0 ∧ ∀ i, i ∉ S → i ≠ j → (y ᵥ* H) i = 0) :
    IsCoordRecoverableFrom H.checkedBy j S := by
  classical
  obtain ⟨y, hyj, hy0⟩ := h
  rw [isCoordRecoverableFrom_iff_ker]; intro c hc hcS
  rw [Matrix.mem_checkedBy_iff] at hc
  have hdot : (y ᵥ* H) ⬝ᵥ c = 0 := by rw [← Matrix.dotProduct_mulVec, hc, dotProduct_zero]
  rw [dotProduct, Finset.sum_eq_single j] at hdot
  · exact (mul_eq_zero.mp hdot).resolve_left hyj
  · intro i _ hij; by_cases hiS : i ∈ S
    · simp [hcS i hiS]
    · simp [hy0 i hiS hij]
  · simp

/-- Unconditional column-span criterion for coordinate recoverability in `H.checkedBy`. -/
theorem isCoordRecoverableFrom_checkedBy_of_col_notMem_span {F ι ρ : Type*} [Field F]
    [Fintype ι] {H : Matrix ρ ι F} {j : ι} {S : Set ι}
    (h : H.col j ∉ Submodule.span F (H.col '' {i | i ∉ S ∧ i ≠ j})) :
    IsCoordRecoverableFrom H.checkedBy j S := by
  classical
  rw [isCoordRecoverableFrom_iff_ker]; intro c hc hcS; by_contra hcj
  rw [Matrix.mem_checkedBy_iff, mulVec_eq_sum_col] at hc
  let U : Finset ι := Finset.univ.filter fun i ↦ i ∉ S ∧ i ≠ j
  have hsubU : U ⊆ Finset.univ.erase j := fun i hi ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.2, Finset.mem_univ i⟩
  have hsplit : c j • H.col j + ∑ i ∈ U, c i • H.col i = 0 := by
    rw [← hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1; refine Finset.sum_subset hsubU fun i hi hiU ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hiS : i ∈ S := by
      by_contra hnS; exact hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnS, hij⟩)
    simp [hcS i hiS]
  have hcol_eq : H.col j = ∑ i ∈ U, (-(c j)⁻¹ * c i) • H.col i := by
    have hneg : c j • H.col j = -∑ i ∈ U, c i • H.col i := eq_neg_of_add_eq_zero_left hsplit
    calc H.col j = (c j)⁻¹ • (c j • H.col j) := (inv_smul_smul₀ hcj _).symm
      _ = (c j)⁻¹ • (-∑ i ∈ U, c i • H.col i) := by rw [hneg]
      _ = ∑ i ∈ U, (-(c j)⁻¹ * c i) • H.col i := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_mul, neg_smul, mul_smul]
  refine h (hcol_eq ▸ sum_mem fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩))

/-- Column-span characterization of coordinate recoverability in `H.checkedBy` when `j ∉ S`. -/
theorem isCoordRecoverableFrom_checkedBy_iff_col_notMem_span {F ι ρ : Type*} [Field F]
    [Fintype ι] {H : Matrix ρ ι F} {j : ι} {S : Set ι} (hj : j ∉ S) :
    IsCoordRecoverableFrom H.checkedBy j S ↔
      H.col j ∉ Submodule.span F (H.col '' (S ∪ {j})ᶜ) := by
  classical
  have hset : ((S ∪ {j})ᶜ : Set ι) = {i | i ∉ S ∧ i ≠ j} := by ext i; simp [not_or, and_comm]
  refine ⟨fun hrec hmem ↦ ?_, fun hnot ↦ isCoordRecoverableFrom_checkedBy_of_col_notMem_span
    (hset ▸ hnot)⟩
  rw [hset] at hmem
  let U : Finset ι := Finset.univ.filter fun i ↦ i ∉ S ∧ i ≠ j
  have hmem_range : H.col j ∈ Submodule.span F (Set.range fun i : U ↦ H.col i.val) := by
    convert hmem using 2; ext v; simp [U]
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_range
  rw [Finsupp.sum_fintype g (fun i a ↦ a • H.col i.val) fun _ ↦ zero_smul F _] at hg
  let c : ι → F := fun i ↦ if i = j then 1 else if hi : i ∈ U then -g ⟨i, hi⟩ else 0
  have hc_mem : c ∈ H.checkedBy := by
    rw [Matrix.mem_checkedBy_iff, mulVec_eq_sum_col, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hcj : c j • H.col j = H.col j := by simp [c]
    have hsub : U ⊆ Finset.univ.erase j := fun i hi ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.2, Finset.mem_univ i⟩
    have hrest : ∑ i ∈ Finset.univ.erase j, c i • H.col i = -H.col j := by
      rw [← Finset.sum_subset hsub fun i hi hiU ↦ by simp [c, (Finset.mem_erase.mp hi).1, hiU]]
      have hu_sum : ∑ i ∈ U, c i • H.col i = -∑ x : U, g x • H.col x.val := by
        rw [← Finset.sum_attach U, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [c, (Finset.mem_filter.mp x.property).2.2, x.property, neg_smul]
      rw [hu_sum, hg]
    rw [hcj, hrest, add_neg_cancel]
  have hc_S : ∀ i ∈ S, c i = 0 := fun i hiS ↦ by
    simp [c, show i ≠ j from fun h ↦ hj (h ▸ hiS),
      show i ∉ U from fun h ↦ (Finset.mem_filter.mp h).2.1 hiS]
  have hcj0 : c j = 0 := hrec.eq_zero hc_mem hc_S
  simp [c] at hcj0

/-- Three-way `List.TFAE` equivalence between coordinate recoverability in `H.checkedBy`, column
non-membership in the complementary erased span, and dual-codeword existence when `j ∉ S`. -/
theorem isCoordRecoverableFrom_checkedBy_tfae {F ι ρ : Type*} [Field F] [Fintype ι] [Fintype ρ]
    (H : Matrix ρ ι F) {j : ι} {S : Set ι} (hj : j ∉ S) :
    List.TFAE
      [IsCoordRecoverableFrom H.checkedBy j S,
       H.col j ∉ Submodule.span F (H.col '' (S ∪ {j})ᶜ),
       ∃ y : ρ → F, (y ᵥ* H) j ≠ 0 ∧ ∀ i, i ∉ S → i ≠ j → (y ᵥ* H) i = 0] := by
  classical
  tfae_have 1 → 2 := (isCoordRecoverableFrom_checkedBy_iff_col_notMem_span hj).mp
  tfae_have 2 → 3 := fun hnot ↦ by
    obtain ⟨φ, hφj, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let y : ρ → F := fun r ↦ φ (Pi.single r 1)
    have hvec : ∀ i : ι, (y ᵥ* H) i = φ (H.col i) := fun i ↦ by
      have hcol : H.col i = ∑ r : ρ, H r i • Pi.single r (1 : F) := by ext r; simp [Pi.single_apply]
      conv_rhs => rw [hcol, map_sum]
      simp [Matrix.vecMul, dotProduct, y, mul_comm]
    refine ⟨y, by rwa [hvec], fun i hiS hij ↦ ?_⟩
    rw [hvec]
    have hmem_span : H.col i ∈ Submodule.span F (H.col '' (S ∪ {j})ᶜ) :=
      Submodule.subset_span ⟨i, by simp [hiS, hij], rfl⟩
    exact (Submodule.mem_bot (R := F)).mp (hφ0 ▸ Submodule.mem_map_of_mem hmem_span)
  tfae_have 3 → 1 := isCoordRecoverableFrom_checkedBy_of_exists_vecMul
  tfae_finish

/-- Dual-codeword characterization of coordinate recoverability in `H.checkedBy` when `j ∉ S`. -/
theorem isCoordRecoverableFrom_checkedBy_iff_exists_vecMul {F ι ρ : Type*} [Field F]
    [Fintype ι] [Fintype ρ] {H : Matrix ρ ι F} {j : ι} {S : Set ι} (hj : j ∉ S) :
    IsCoordRecoverableFrom H.checkedBy j S ↔
      ∃ y : ρ → F, (y ᵥ* H) j ≠ 0 ∧ ∀ i, i ∉ S → i ≠ j → (y ᵥ* H) i = 0 :=
  (isCoordRecoverableFrom_checkedBy_tfae H hj).out 1 3

/-- Column linear-independence characterization of subset recoverability in `H.checkedBy`. -/
theorem isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col {F ι ρ : Type*} [Field F]
    [Fintype ι] {H : Matrix ρ ι F} {A : Set ι} :
    IsSubsetRecoverableFromCompl H.checkedBy A ↔ LinearIndepOn F H.col A := by
  classical
  rw [isSubsetRecoverableFromCompl_iff_ker, linearIndepOn_iff']
  constructor
  · intro hker t g htA hsum i hit
    let c : ι → F := fun k ↦ if k ∈ t then g k else 0
    have hc_mem : c ∈ H.checkedBy := by
      rw [Matrix.mem_checkedBy_iff, mulVec_eq_sum_col]
      have heq : (∑ k, c k • H.col k) = ∑ k ∈ t, g k • H.col k := by
        simp [c, ite_smul, Finset.sum_ite_mem]
      rw [heq, hsum]
    have hc_compl : ∀ k, k ∉ A → c k = 0 := fun k hkA ↦ by
      simp [c, show k ∉ t from fun hkt ↦ hkA (htA hkt)]
    simpa [c, hit] using congr_fun (hker hc_mem hc_compl) i
  · intro hli c hc hcompl
    rw [Matrix.mem_checkedBy_iff, mulVec_eq_sum_col] at hc
    let t : Finset ι := A.toFinset
    have htA : (t : Set ι) ⊆ A := by simp [t]
    have hsum : ∑ i ∈ t, c i • H.col i = 0 := by
      rw [← hc]; refine Finset.sum_subset (Finset.subset_univ t) fun i _ hit ↦ ?_
      simp [hcompl i (by simpa [t] using hit)]
    ext i; by_cases hiA : i ∈ A
    · exact hli t c htA hsum i (by simpa [t] using hiA)
    · exact hcompl i hiA

/-- Minor determinant criterion for subset recoverability of `Set.range f` in `H.checkedBy`. -/
theorem isSubsetRecoverableFromCompl_checkedBy_range_iff_det_ne_zero {F ι : Type*} [Field F]
    [Fintype ι] {m : ℕ} {H : Matrix (Fin m) ι F} (f : Fin m ↪ ι) :
    IsSubsetRecoverableFromCompl H.checkedBy (Set.range f) ↔ (H.submatrix id f).det ≠ 0 := by
  rw [isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col,
    linearIndepOn_range_iff f.injective H.col]
  change LinearIndependent F (H.submatrix id f).col ↔ _
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Contiguous interval determinant characterization for `{i : Fin n | t ≤ i.1 ∧ i.1 < t + m}`. -/
theorem isSubsetRecoverableFromCompl_checkedBy_Ico_iff_det_ne_zero {F : Type*} [Field F]
    {m n t : ℕ} (htm : t + m ≤ n) {H : Matrix (Fin m) (Fin n) F} :
    IsSubsetRecoverableFromCompl H.checkedBy {i : Fin n | t ≤ i.val ∧ i.val < t + m} ↔
      (H.submatrix id (fun r : Fin m ↦ (⟨t + r.val, by omega⟩ : Fin n))).det ≠ 0 := by
  let fn : Fin m → Fin n := fun r ↦ ⟨t + r.val, by omega⟩
  have hfn_inj : Function.Injective fn := fun r₁ r₂ h ↦ Fin.ext (by
    have hval := congr_arg Fin.val h; dsimp only [fn] at hval; omega)
  let f : Fin m ↪ Fin n := ⟨fn, hfn_inj⟩
  have hrange : Set.range f = {i : Fin n | t ≤ i.val ∧ i.val < t + m} := by
    ext i; simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, rfl⟩; have hr := r.isLt
      change t ≤ t + r.val ∧ t + r.val < t + m; exact ⟨Nat.le_add_right t r.val, by omega⟩
    · rintro ⟨hti, hlt⟩
      exact ⟨⟨i.val - t, by omega⟩, Fin.ext (by change t + (i.val - t) = i.val; omega)⟩
  rw [← hrange, isSubsetRecoverableFromCompl_checkedBy_range_iff_det_ne_zero f]; rfl

/-- Contiguous interval determinant criterion for subset recoverability in `H.checkedBy`. -/
theorem isSubsetRecoverableFromCompl_checkedBy_Ico_of_det_ne_zero {F : Type*} [Field F]
    {m n t : ℕ} (htm : t + m ≤ n) {H : Matrix (Fin m) (Fin n) F}
    (hdet : (H.submatrix id (fun r : Fin m ↦ (⟨t + r.val, by omega⟩ : Fin n))).det ≠ 0) :
    IsSubsetRecoverableFromCompl H.checkedBy {i : Fin n | t ≤ i.val ∧ i.val < t + m} :=
  (isSubsetRecoverableFromCompl_checkedBy_Ico_iff_det_ne_zero htm).mpr hdet

end ParityCheckRecoverability

/-! ### 3. Scalar erasure-recovery properties B1, R1, B2, and R2 -/

section ScalarRecovery

private lemma ncard_Ico_fin_eq {n s m : ℕ} (hsm : s + m ≤ n) :
    ({i : Fin n | s ≤ i.val ∧ i.val < s + m} : Set (Fin n)).ncard = m := by
  let φ : Fin m → Fin n := fun r ↦ ⟨s + r.val, by omega⟩
  have hφ_inj : Function.Injective φ := fun r₁ r₂ hr ↦ Fin.ext (by
    have hval := congr_arg Fin.val hr; dsimp only [φ] at hval; omega)
  have hrange : ({i : Fin n | s ≤ i.val ∧ i.val < s + m} : Set (Fin n)) = Set.range φ := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hsi, hlt⟩
      exact ⟨⟨i.val - s, by omega⟩, Fin.ext (by change s + (i.val - s) = i.val; omega)⟩
    · rintro ⟨r, rfl⟩; have hr := r.isLt
      change s ≤ s + r.val ∧ s + r.val < s + m; exact ⟨Nat.le_add_right s r.val, by omega⟩
  rw [hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_fin]

/-- **Scalar recovery property B1** (early burst recovery with delay `τ`). -/
def IsScalarRecoveryB1 (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ j : Fin n, j.val < b - a →
    IsCoordRecoverableFrom C j {i : Fin n | i.val < j.val ∨ (j.val + b ≤ i.val ∧ i.val ≤ j.val + τ)}

/-- Explicit unfolding equation for `IsScalarRecoveryB1`. -/
theorem isScalarRecoveryB1_def (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsScalarRecoveryB1 a b τ C =
      ∀ j : Fin n, j.val < b - a →
        IsCoordRecoverableFrom C j
          {i : Fin n | i.val < j.val ∨ (j.val + b ≤ i.val ∧ i.val ≤ j.val + τ)} := by
  rfl

/-- **Scalar recovery property R1** (early random-erasure recovery with delay `τ`). -/
def IsScalarRecoveryR1 (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ j : Fin n, j.val < b - a → ∀ A : Set (Fin n), j ∈ A →
    (∀ i ∈ A, j.val ≤ i.val ∧ i.val ≤ j.val + τ) → A.ncard ≤ a →
    IsCoordRecoverableFrom C j {i : Fin n | i.val ≤ j.val + τ ∧ i ∉ A}

/-- Explicit unfolding equation for `IsScalarRecoveryR1`. -/
theorem isScalarRecoveryR1_def (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsScalarRecoveryR1 a b τ C =
      ∀ j : Fin n, j.val < b - a → ∀ A : Set (Fin n), j ∈ A →
        (∀ i ∈ A, j.val ≤ i.val ∧ i.val ≤ j.val + τ) → A.ncard ≤ a →
        IsCoordRecoverableFrom C j {i : Fin n | i.val ≤ j.val + τ ∧ i ∉ A} := by rfl

/-- **Scalar recovery property B2** (late burst recovery). -/
def IsScalarRecoveryB2 (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ t : ℕ, b - a ≤ t → t ≤ τ + 1 - a →
    IsSubsetRecoverableFromCompl C {i : Fin n | t ≤ i.val ∧ i.val < t + b}

/-- Explicit unfolding equation for `IsScalarRecoveryB2`. -/
theorem isScalarRecoveryB2_def (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsScalarRecoveryB2 a b τ C =
      ∀ t : ℕ, b - a ≤ t → t ≤ τ + 1 - a →
        IsSubsetRecoverableFromCompl C {i : Fin n | t ≤ i.val ∧ i.val < t + b} := by rfl

/-- **Scalar recovery property R2** (late random-erasure recovery). -/
def IsScalarRecoveryR2 (a b _ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ A : Set (Fin n), (∀ i ∈ A, b - a ≤ i.val) → A.ncard ≤ a →
    IsSubsetRecoverableFromCompl C A

/-- Explicit unfolding equation for `IsScalarRecoveryR2`. -/
theorem isScalarRecoveryR2_def (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsScalarRecoveryR2 a b τ C =
      ∀ A : Set (Fin n), (∀ i ∈ A, b - a ≤ i.val) → A.ncard ≤ a →
        IsSubsetRecoverableFromCompl C A := by rfl

/-- Combined `(a, b, τ)` scalar streaming recoverability predicate (`B1 ∧ R1 ∧ B2 ∧ R2`). -/
def IsScalarStreamingRecoverable (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  IsScalarRecoveryB1 a b τ C ∧ IsScalarRecoveryR1 a b τ C ∧
    IsScalarRecoveryB2 a b τ C ∧ IsScalarRecoveryR2 a b τ C

/-- Explicit unfolding equation for `IsScalarStreamingRecoverable`. -/
theorem isScalarStreamingRecoverable_def (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsScalarStreamingRecoverable a b τ C =
      (IsScalarRecoveryB1 a b τ C ∧ IsScalarRecoveryR1 a b τ C ∧
        IsScalarRecoveryB2 a b τ C ∧ IsScalarRecoveryR2 a b τ C) := by rfl

/-- Property B1 projection of `IsScalarStreamingRecoverable`. -/
theorem IsScalarStreamingRecoverable.b1 {a b τ : ℕ} {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (h : IsScalarStreamingRecoverable a b τ C) :
    IsScalarRecoveryB1 a b τ C := h.1

/-- Property R1 projection of `IsScalarStreamingRecoverable`. -/
theorem IsScalarStreamingRecoverable.r1 {a b τ : ℕ} {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (h : IsScalarStreamingRecoverable a b τ C) :
    IsScalarRecoveryR1 a b τ C := h.2.1

/-- Property B2 projection of `IsScalarStreamingRecoverable`. -/
theorem IsScalarStreamingRecoverable.b2 {a b τ : ℕ} {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (h : IsScalarStreamingRecoverable a b τ C) :
    IsScalarRecoveryB2 a b τ C := h.2.2.1

/-- Property R2 projection of `IsScalarStreamingRecoverable`. -/
theorem IsScalarStreamingRecoverable.r2 {a b τ : ℕ} {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (h : IsScalarStreamingRecoverable a b τ C) :
    IsScalarRecoveryR2 a b τ C := h.2.2.2

/-- Vacuous satisfaction of `IsScalarRecoveryB1` whenever `b ≤ a`. -/
theorem isScalarRecoveryB1_of_le {a b τ : ℕ} (hba : b ≤ a) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : IsScalarRecoveryB1 a b τ C :=
  fun _ hj ↦ (by omega : False).elim

/-- Vacuous satisfaction of `IsScalarRecoveryR1` whenever `b ≤ a`. -/
theorem isScalarRecoveryR1_of_le {a b τ : ℕ} (hba : b ≤ a) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : IsScalarRecoveryR1 a b τ C :=
  fun _ hj ↦ (by omega : False).elim

/-- Exact-cardinality (`A.ncard = a`) equivalence for `IsScalarRecoveryR1` when `a ≤ τ` and
`n = τ + 1 + (b - a)`. -/
theorem isScalarRecoveryR1_iff_ncard_eq {a b τ n : ℕ} (haτ : a ≤ τ)
    (hn : n = τ + 1 + (b - a)) {F : Type*} [Field F] {C : TauCeti.LinearCode F (Fin n)} :
    IsScalarRecoveryR1 a b τ C ↔
      ∀ j : Fin n, j.val < b - a → ∀ A : Set (Fin n), j ∈ A →
        (∀ i ∈ A, j.val ≤ i.val ∧ i.val ≤ j.val + τ) → A.ncard = a →
        IsCoordRecoverableFrom C j {i : Fin n | i.val ≤ j.val + τ ∧ i ∉ A} := by
  refine ⟨fun h j hj A hjA hA hcard ↦ h j hj A hjA hA hcard.le, fun h j hj A hjA hA hcard ↦ ?_⟩
  let W : Set (Fin n) := {i : Fin n | j.val ≤ i.val ∧ i.val < j.val + (τ + 1)}
  have hAW : A ⊆ W := fun i hi ↦ ⟨(hA i hi).1, by have := (hA i hi).2; omega⟩
  have hW_card : W.ncard = τ + 1 := ncard_Ico_fin_eq (by omega)
  obtain ⟨A', hAA', hA'W, hA'card⟩ := Set.exists_subsuperset_card_eq hAW hcard (by omega)
  refine (h j hj A' (hAA' hjA) (fun i hi ↦ ⟨(hA'W hi).1, by have := (hA'W hi).2; omega⟩)
    hA'card).mono fun i ⟨hiτ, hiA'⟩ ↦ ⟨hiτ, fun hiA ↦ hiA' (hAA' hiA)⟩

/-- Exact-cardinality (`A.ncard = a`) equivalence for `IsScalarRecoveryR2` when `a ≤ τ` and
`n = τ + 1 + (b - a)`. -/
theorem isScalarRecoveryR2_iff_ncard_eq {a b τ n : ℕ} (haτ : a ≤ τ)
    (hn : n = τ + 1 + (b - a)) {F : Type*} [Field F] {C : TauCeti.LinearCode F (Fin n)} :
    IsScalarRecoveryR2 a b τ C ↔
      ∀ A : Set (Fin n), (∀ i ∈ A, b - a ≤ i.val) → A.ncard = a →
        IsSubsetRecoverableFromCompl C A := by
  refine ⟨fun h A hA hcard ↦ h A hA hcard.le, fun h A hA hcard ↦ ?_⟩
  let W : Set (Fin n) := {i : Fin n | b - a ≤ i.val ∧ i.val < (b - a) + (τ + 1)}
  have hAW : A ⊆ W := fun i hi ↦ ⟨hA i hi, by have := i.isLt; omega⟩
  have hW_card : W.ncard = τ + 1 := ncard_Ico_fin_eq (by omega)
  obtain ⟨A', hAA', hA'W, hA'card⟩ := Set.exists_subsuperset_card_eq hAW hcard (by omega)
  exact (h A' (fun i hi ↦ (hA'W hi).1) hA'card).anti hAA'

end ScalarRecovery

/-! ### 4. Unique systematic scalar encoding from property B2 -/

section SystematicScalarEncoder

/-- Rank–nullity bound `n - b ≤ Module.finrank F H.checkedBy` for `H : Matrix (Fin b) (Fin n) F`. -/
theorem sub_le_finrank_checkedBy {F : Type*} [Field F] {b n : ℕ} (H : Matrix (Fin b) (Fin n) F) :
    n - b ≤ Module.finrank F H.checkedBy := by
  rw [Matrix.finrank_checkedBy, Fintype.card_fin]
  have hle : H.rank ≤ b := by simpa using H.rank_le_height
  omega

/-- Specializing `IsScalarRecoveryB2` at `t = k = τ + 1 - a` recovers `{i : Fin n | k ≤ i.1}` from
its complement whenever `a ≤ b ≤ τ` and `n = τ + 1 + (b - a)`. -/
theorem IsScalarRecoveryB2.isSubsetRecoverableFromCompl_ge {F : Type*} [Field F]
    {a b τ k n : ℕ} (hab : a ≤ b) (hbτ : b ≤ τ) (hn : n = τ + 1 + (b - a))
    (hk : k = τ + 1 - a) {C : TauCeti.LinearCode F (Fin n)} (hb2 : IsScalarRecoveryB2 a b τ C) :
    IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val} := by
  have ht := hb2 k (by omega) (by omega)
  have hset : {i : Fin n | k ≤ i.val ∧ i.val < k + b} = {i : Fin n | k ≤ i.val} := by
    ext i; have := i.isLt; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _; omega
  rwa [hset] at ht

section TailRecoverable

variable {F : Type*} [Field F] {k n : ℕ} {C : TauCeti.LinearCode F (Fin n)}

private def firstCoordsProj (hkn : k ≤ n) (C : TauCeti.LinearCode F (Fin n)) :
    C →ₗ[F] (Fin k → F) where
  toFun c i := c.val (Fin.castLE hkn i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma injective_firstCoordsProj (hkn : k ≤ n)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) :
    Function.Injective (firstCoordsProj hkn C) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
  rw [LinearMap.mem_ker] at hc; apply Subtype.ext
  refine hrec.eq_zero c.property fun i hi ↦ ?_
  have hlt : i.val < k := by simpa using hi
  simpa [firstCoordsProj, Fin.castLE] using congr_fun hc ⟨i.val, hlt⟩

private lemma bijective_firstCoordsProj (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) :
    Function.Bijective (firstCoordsProj hkn C) := by
  have hinj := injective_firstCoordsProj hkn hrec
  refine ⟨hinj, ?_⟩; rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
  have hrange := LinearMap.finrank_range_of_inj hinj
  have hle : Module.finrank F (LinearMap.range (firstCoordsProj hkn C)) ≤
      Module.finrank F (Fin k → F) := Submodule.finrank_le _
  have hpi : Module.finrank F (Fin k → F) = k := by simp
  omega

/-- Exact dimension `Module.finrank F C = k` when `k ≤ Module.finrank F C` and `{i | k ≤ i.1}` is
recoverable from its complement. -/
theorem finrank_eq_of_isSubsetRecoverableFromCompl (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) : Module.finrank F C = k := by
  have hle : Module.finrank F C ≤ Module.finrank F (Fin k → F) :=
    (LinearMap.finrank_range_of_inj (injective_firstCoordsProj hkn hrec)).symm.trans_le
      (Submodule.finrank_le _)
  have hpi : Module.finrank F (Fin k → F) = k := by simp
  omega

/-- Linear isomorphism `C ≃ₗ[F] (Fin k → F)` projecting onto the first `k` coordinates. -/
noncomputable def firstCoordsLinearEquiv (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) : C ≃ₗ[F] (Fin k → F) :=
  LinearEquiv.ofBijective (firstCoordsProj hkn C) (bijective_firstCoordsProj hkn hdim hrec)

@[simp, grind =]
theorem firstCoordsLinearEquiv_apply (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) (c : C) (i : Fin k) :
    firstCoordsLinearEquiv hkn hdim hrec c i = c.val (Fin.castLE hkn i) := by rfl

@[simp, grind =]
theorem firstCoordsLinearEquiv_symm_apply_castLE (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) (m : Fin k → F) (i : Fin k) :
    ((firstCoordsLinearEquiv hkn hdim hrec).symm m : Fin n → F) (Fin.castLE hkn i) = m i :=
  congr_fun ((firstCoordsLinearEquiv hkn hdim hrec).apply_symm_apply m) i

/-- The first `k` coordinates `{i : Fin n | i.1 < k}` form an information set of `C`. -/
theorem isInformationSet_lt_of_isSubsetRecoverableFromCompl (hkn : k ≤ n)
    (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) :
    TauCeti.IsInformationSet C {i : Fin n | i.val < k} := by
  rw [TauCeti.isInformationSet_def]
  let e : {i : Fin n // i ∈ {i : Fin n | i.val < k}} ≃ Fin k :=
    ⟨fun i ↦ ⟨i.val.val, i.property⟩, fun j ↦ ⟨Fin.castLE hkn j, j.isLt⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  have hcomp : (fun (c : C) (i : {i : Fin n // i ∈ {i : Fin n | i.val < k}}) ↦ c.val i.val) =
      (fun (f : Fin k → F) i ↦ f (e i)) ∘ ⇑(firstCoordsLinearEquiv hkn hdim hrec) := by rfl
  rw [hcomp]
  exact (Equiv.piCongrLeft' (fun _ ↦ F) e).symm.bijective.comp
    (firstCoordsLinearEquiv hkn hdim hrec).bijective

/-- Unique systematic `F`-linear scalar encoder `(Fin k → F) →ₗ[F] (Fin n → F)` into `C`. -/
noncomputable def systematicScalarEncoder (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) :
    (Fin k → F) →ₗ[F] (Fin n → F) :=
  C.subtype.comp (firstCoordsLinearEquiv hkn hdim hrec).symm.toLinearMap

/-- Explicit unfolding equation for `systematicScalarEncoder`. -/
theorem systematicScalarEncoder_def (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) :
    systematicScalarEncoder hkn hdim hrec =
      C.subtype.comp (firstCoordsLinearEquiv hkn hdim hrec).symm.toLinearMap := by rfl

/-- Every word encoded by `systematicScalarEncoder` belongs to `C`. -/
@[simp]
theorem systematicScalarEncoder_mem (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) (m : Fin k → F) :
    systematicScalarEncoder hkn hdim hrec m ∈ C :=
  ((firstCoordsLinearEquiv hkn hdim hrec).symm m).property

/-- `systematicScalarEncoder` fixes each of the first `k` coordinates `Fin.castLE hkn i`. -/
@[simp, grind =]
theorem systematicScalarEncoder_apply_castLE (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) (m : Fin k → F) (i : Fin k) :
    systematicScalarEncoder hkn hdim hrec m (Fin.castLE hkn i) = m i :=
  firstCoordsLinearEquiv_symm_apply_castLE hkn hdim hrec m i

/-- Evaluation of `systematicScalarEncoder` at any `j : Fin n` with `j.1 < k`. -/
theorem systematicScalarEncoder_apply_lt (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val}) (m : Fin k → F)
    {j : Fin n} (hj : j.val < k) :
    systematicScalarEncoder hkn hdim hrec m j = m ⟨j.val, hj⟩ :=
  systematicScalarEncoder_apply_castLE hkn hdim hrec m ⟨j.val, hj⟩

/-- **Uniqueness of the systematic scalar encoder** among all maps `(Fin k → F) → (Fin n → F)` with
range in `C` fixing the first `k` coordinates. -/
theorem eq_systematicScalarEncoder_of_mem_of_castLE (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val})
    {σ' : (Fin k → F) → (Fin n → F)} (hmem : ∀ m, σ' m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ' m (Fin.castLE hkn i) = m i) :
    σ' = ⇑(systematicScalarEncoder hkn hdim hrec) := by
  ext m j
  have heq : (⟨σ' m, hmem m⟩ : C) = (firstCoordsLinearEquiv hkn hdim hrec).symm m :=
    (firstCoordsLinearEquiv hkn hdim hrec).injective <| by
      rw [(firstCoordsLinearEquiv hkn hdim hrec).apply_symm_apply]; ext i; exact hsys m i
  exact congr_fun (congr_arg Subtype.val heq) j

/-- Linear-map uniqueness of `systematicScalarEncoder`. -/
theorem eq_systematicScalarEncoder_linearMap (hkn : k ≤ n) (hdim : k ≤ Module.finrank F C)
    (hrec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.val})
    {σ' : (Fin k → F) →ₗ[F] (Fin n → F)} (hmem : ∀ m, σ' m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ' m (Fin.castLE hkn i) = m i) :
    σ' = systematicScalarEncoder hkn hdim hrec :=
  DFunLike.coe_injective (eq_systematicScalarEncoder_of_mem_of_castLE hkn hdim hrec hmem hsys)

end TailRecoverable

/-- Exact code dimension `Module.finrank F C = k` under `IsScalarRecoveryB2`. -/
theorem IsScalarRecoveryB2.finrank_eq {F : Type*} [Field F] {a b τ k n : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) (hn : n = τ + 1 + (b - a)) (hk : k = τ + 1 - a)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : k ≤ Module.finrank F C)
    (hb2 : IsScalarRecoveryB2 a b τ C) : Module.finrank F C = k :=
  finrank_eq_of_isSubsetRecoverableFromCompl (by omega) hdim
    (hb2.isSubsetRecoverableFromCompl_ge hab hbτ hn hk)

/-- Information-set property of `{i : Fin n | i.1 < k}` under `IsScalarRecoveryB2`. -/
theorem IsScalarRecoveryB2.isInformationSet_lt {F : Type*} [Field F] {a b τ k n : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) (hn : n = τ + 1 + (b - a)) (hk : k = τ + 1 - a)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : k ≤ Module.finrank F C)
    (hb2 : IsScalarRecoveryB2 a b τ C) : TauCeti.IsInformationSet C {i : Fin n | i.val < k} :=
  isInformationSet_lt_of_isSubsetRecoverableFromCompl (by omega) hdim
    (hb2.isSubsetRecoverableFromCompl_ge hab hbτ hn hk)

end SystematicScalarEncoder

/-! ### 5. Diagonal embedding and Krishnan–Shukla–Kumar sufficiency -/

section DiagonalEmbeddingBasic

/-- The `d`-th diagonal message vector (`d : ℤ`) of `u`, guarded by `0 ≤ d + i.1`. -/
def diagonalMsg {F : Type*} [Zero F] {k : ℕ} (d : ℤ) (u : ℕ → Fin k → F) : Fin k → F :=
  fun i ↦ if 0 ≤ d + (i.val : ℤ) then u (d + (i.val : ℤ)).toNat i else 0

/-- Explicit unfolding equation for `diagonalMsg`. -/
theorem diagonalMsg_def {F : Type*} [Zero F] {k : ℕ} (d : ℤ) (u : ℕ → Fin k → F) :
    diagonalMsg d u =
      fun i ↦ if 0 ≤ d + (i.val : ℤ) then u (d + (i.val : ℤ)).toNat i else 0 := by rfl

/-- Coordinate formula for `diagonalMsg`. -/
theorem diagonalMsg_apply {F : Type*} [Zero F] {k : ℕ} (d : ℤ) (u : ℕ → Fin k → F) (i : Fin k) :
    diagonalMsg d u i = if 0 ≤ d + (i.val : ℤ) then u (d + (i.val : ℤ)).toNat i else 0 := by rfl

@[simp, grind =]
theorem diagonalMsg_apply_of_nonneg {F : Type*} [Zero F] {k : ℕ} {d : ℤ} (u : ℕ → Fin k → F)
    {i : Fin k} (hd : 0 ≤ d + (i.val : ℤ)) : diagonalMsg d u i = u (d + (i.val : ℤ)).toNat i := by
  simp [diagonalMsg, hd]

@[simp, grind =]
theorem diagonalMsg_apply_of_lt {F : Type*} [Zero F] {k : ℕ} {d : ℤ} (u : ℕ → Fin k → F)
    {i : Fin k} (hd : d + (i.val : ℤ) < 0) : diagonalMsg d u i = 0 := by
  simp [diagonalMsg, not_le.mpr hd]

@[simp]
theorem diagonalMsg_natCast_apply {F : Type*} [Zero F] {k : ℕ} (t : ℕ) (u : ℕ → Fin k → F)
    (i : Fin k) : diagonalMsg (t : ℤ) u i = u (t + i.val) i := by
  rw [diagonalMsg_apply_of_nonneg u (by omega),
    show ((t : ℤ) + (i.val : ℤ)).toNat = t + i.val by omega]

@[simp]
theorem diagonalMsg_zero {F : Type*} [Zero F] {k : ℕ} (d : ℤ) :
    diagonalMsg d (0 : ℕ → Fin k → F) = 0 := by ext i; simp [diagonalMsg]

@[simp]
theorem diagonalMsg_add {F : Type*} [AddZeroClass F] {k : ℕ} (d : ℤ) (u₁ u₂ : ℕ → Fin k → F) :
    diagonalMsg d (u₁ + u₂) = diagonalMsg d u₁ + diagonalMsg d u₂ := by
  ext i; simp only [diagonalMsg, Pi.add_apply]; split_ifs <;> simp

@[simp]
theorem diagonalMsg_smul {R F : Type*} [Semiring R] [AddCommMonoid F] [Module R F] {k : ℕ}
    (d : ℤ) (c : R) (u : ℕ → Fin k → F) : diagonalMsg d (c • u) = c • diagonalMsg d u := by
  ext i; simp only [diagonalMsg, Pi.smul_apply]; split_ifs <;> simp

section Semiring

variable {F : Type*} [Semiring F] {k n : ℕ}

/-- `F`-linear map extracting `diagonalMsg d u` from `u : ℕ → Fin k → F`. -/
@[expose] def diagonalMsgLinearMap (d : ℤ) : (ℕ → Fin k → F) →ₗ[F] (Fin k → F) where
  toFun := diagonalMsg d
  map_add' := diagonalMsg_add d
  map_smul' c u := by simp

/-- Explicit unfolding equation for `diagonalMsgLinearMap`. -/
theorem diagonalMsgLinearMap_def (d : ℤ) :
    diagonalMsgLinearMap (F := F) (k := k) d =
      { toFun := diagonalMsg d
        map_add' := diagonalMsg_add d
        map_smul' := (diagonalMsgLinearMap d).map_smul' } := by rfl

@[simp]
theorem diagonalMsgLinearMap_apply (d : ℤ) (u : ℕ → Fin k → F) :
    diagonalMsgLinearMap d u = diagonalMsg d u := by rfl

/-- `F`-linear map sending `u : ℕ → Fin k → F` to the diagonal codeword `σ (diagonalMsg d u)`. -/
def diagonalCodeword (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (d : ℤ) :
    (ℕ → Fin k → F) →ₗ[F] (Fin n → F) :=
  σ.comp (diagonalMsgLinearMap d)

/-- Explicit unfolding equation for `diagonalCodeword`. -/
theorem diagonalCodeword_def (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (d : ℤ) :
    diagonalCodeword σ d = σ.comp (diagonalMsgLinearMap d) := by rfl

@[simp]
theorem diagonalCodeword_apply (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (d : ℤ) (u : ℕ → Fin k → F) :
    diagonalCodeword σ d u = σ (diagonalMsg d u) := by rfl

/-- Diagonal-embedding packet encoder `(ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)` sending
`u t r ↦ σ (diagonalMsg ((t : ℤ) - (r.1 : ℤ)) u) r`. -/
@[expose] def diagonalEmbed (σ : (Fin k → F) →ₗ[F] (Fin n → F)) :
    (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F) where
  toFun u t r := σ (diagonalMsg ((t : ℤ) - (r.val : ℤ)) u) r
  map_add' u₁ u₂ := by ext t r; simp
  map_smul' c u := by ext t r; simp

/-- Explicit unfolding equation for `diagonalEmbed`. -/
theorem diagonalEmbed_def (σ : (Fin k → F) →ₗ[F] (Fin n → F)) :
    diagonalEmbed σ =
      { toFun := fun u t r ↦ σ (diagonalMsg ((t : ℤ) - (r.val : ℤ)) u) r
        map_add' := (diagonalEmbed σ).map_add'
        map_smul' := (diagonalEmbed σ).map_smul' } := by rfl

@[simp, grind =]
theorem diagonalEmbed_apply (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (u : ℕ → Fin k → F)
    (t : ℕ) (r : Fin n) :
    diagonalEmbed σ u t r = σ (diagonalMsg ((t : ℤ) - (r.val : ℤ)) u) r := by rfl

/-- Systematicity of `diagonalEmbed σ` when `σ` fixes the first `k` coordinates. -/
theorem isSystematicPacketEncoder_diagonalEmbed {hkn : k ≤ n}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i) :
    IsSystematicPacketEncoder hkn (diagonalEmbed σ) := by
  rw [isSystematicPacketEncoder_def]; intro t u i
  rw [diagonalEmbed_apply, hsys, diagonalMsg_apply_of_nonneg u (by simp)]
  simp

/-- Causality of `diagonalEmbed σ` when `σ` is systematic on the first `k` coordinates. -/
theorem isCausalPacketEncoder_diagonalEmbed {hkn : k ≤ n}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i) :
    IsCausalPacketEncoder (diagonalEmbed σ) := by
  rw [isCausalPacketEncoder_def]; intro t u₁ u₂ hu; ext r
  by_cases hr : r.val < k
  · have hr_eq : r = Fin.castLE hkn ⟨r.val, hr⟩ := Fin.ext rfl
    rw [hr_eq, isSystematicPacketEncoder_diagonalEmbed hsys t u₁ ⟨r.val, hr⟩,
      isSystematicPacketEncoder_diagonalEmbed hsys t u₂ ⟨r.val, hr⟩, hu t le_rfl]
  · have hmsg :
        diagonalMsg ((t : ℤ) - (r.val : ℤ)) u₁ = diagonalMsg ((t : ℤ) - (r.val : ℤ)) u₂ := by
      ext i; have := i.isLt
      by_cases hd : 0 ≤ (t : ℤ) - (r.val : ℤ) + (i.val : ℤ)
      · rw [diagonalMsg_apply_of_nonneg u₁ hd, diagonalMsg_apply_of_nonneg u₂ hd, hu _ (by omega)]
      · simp [diagonalMsg, hd]
    rw [diagonalEmbed_apply, diagonalEmbed_apply, hmsg]

/-- Membership of `diagonalCodeword σ d u` in `C` when `∀ m, σ m ∈ C`. -/
theorem diagonalCodeword_mem {C : Submodule F (Fin n → F)} {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hmem : ∀ m, σ m ∈ C) (d : ℤ) (u : ℕ → Fin k → F) : diagonalCodeword σ d u ∈ C :=
  hmem (diagonalMsg d u)

/-- For `0 ≤ d + i.1`, coordinate `i` of `diagonalCodeword σ d u` equals
`diagonalEmbed σ u (d + i.1).toNat i`. -/
theorem diagonalCodeword_apply_eq_diagonalEmbed (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (d : ℤ)
    (u : ℕ → Fin k → F) {i : Fin n} (hd : 0 ≤ d + (i.val : ℤ)) :
    diagonalCodeword σ d u i = diagonalEmbed σ u (d + (i.val : ℤ)).toNat i := by
  simp only [diagonalCodeword_apply, diagonalEmbed_apply]
  rw [show (((d + (i.val : ℤ)).toNat : ℤ) - (i.val : ℤ)) = d by omega]

/-- For systematic `σ` and `d + i.1 < 0`, `diagonalCodeword σ d u (Fin.castLE hkn i) = 0`. -/
theorem diagonalCodeword_apply_castLE_of_lt {hkn : k ≤ n} {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i)
    {d : ℤ} (u : ℕ → Fin k → F) {i : Fin k} (hd : d + (i.val : ℤ) < 0) :
    diagonalCodeword σ d u (Fin.castLE hkn i) = 0 := by
  rw [diagonalCodeword_apply, hsys, diagonalMsg_apply_of_lt u hd]

/-- Along any diagonal starting at `t : ℕ`, `diagonalEmbed σ` emits `σ (diagonalMsg t u)`. -/
theorem diagonalEmbed_add_val_eq (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (u : ℕ → Fin k → F) (t : ℕ) :
    (fun i : Fin n ↦ diagonalEmbed σ u (t + i.val) i) = σ (diagonalMsg (t : ℤ) u) := by
  ext i; simp only [diagonalEmbed_apply]
  rw [show (((t + i.val : ℕ) : ℤ) - (i.val : ℤ)) = t by omega]

/-- Membership of the diagonal word `fun i : Fin n ↦ diagonalEmbed σ u (t + i.1) i` in `C`. -/
theorem diagonalEmbed_add_val_mem {C : Submodule F (Fin n → F)} {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hmem : ∀ m, σ m ∈ C) (u : ℕ → Fin k → F) (t : ℕ) :
    (fun i : Fin n ↦ diagonalEmbed σ u (t + i.val) i) ∈ C := by
  rw [diagonalEmbed_add_val_eq σ u t]; exact hmem _

end Semiring

end DiagonalEmbeddingBasic

section KrishnanShuklaKumar

private lemma ncard_erasedDiag_le {n r t τ a : ℕ} {E : Set ℕ}
    (hcard : (E ∩ Set.Icc t (t + τ)).ncard ≤ a) {A : Set (Fin n)}
    (hA : ∀ i ∈ A, r ≤ i.val ∧ i.val ≤ r + τ ∧ t + (i.val - r) ∈ E) : A.ncard ≤ a := by
  let φ : Fin n → ℕ := fun i ↦ t + (i.val - r)
  have hφ_inj : Set.InjOn φ A := fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext (by
    have := (hA i₁ hi₁).1; have := (hA i₂ hi₂).1; dsimp only [φ] at heq; omega)
  have hφ_sub : φ '' A ⊆ E ∩ Set.Icc t (t + τ) := by
    rintro _ ⟨i, hi, rfl⟩; obtain ⟨h1, h2, h3⟩ := hA i hi
    exact ⟨h3, Nat.le_add_right t _, by dsimp only [φ]; omega⟩
  rw [← hφ_inj.ncard_image]
  exact (Set.ncard_le_ncard hφ_sub
    ((Set.finite_Icc t (t + τ)).subset Set.inter_subset_right)).trans hcard

/-- **Krishnan–Shukla–Kumar Diagonal-Embedding Sufficiency Theorem** (`IsStreamingCode` form for
any systematic scalar encoder into `C`). -/
theorem isStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable {F : Type*} [Field F]
    {a b τ k n : ℕ} {hkn : k ≤ n} {C : TauCeti.LinearCode F (Fin n)}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)} (hab : a ≤ b)
    (hn : n = τ + 1 + (b - a)) (hk : k = τ + 1 - a)
    (hC : IsScalarStreamingRecoverable a b τ C) (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i) :
    IsStreamingCode a b τ (diagonalEmbed σ) := by
  have hcausal := isCausalPacketEncoder_diagonalEmbed hsys
  have hsys_pkt := isSystematicPacketEncoder_diagonalEmbed hsys
  rw [isStreamingCode_def]; refine ⟨hcausal, fun E hE ↦ ?_⟩
  rw [isDelayRecoverable_linear_iff]; intro T u hobs
  suffices h_all : ∀ t ≤ T, u t = 0 ∧ diagonalEmbed σ u t = 0 from (h_all T le_rfl).1
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htT
    suffices hu_t : u t = 0 by
      refine ⟨hu_t, ?_⟩
      have heq0 : diagonalEmbed σ u t = diagonalEmbed σ 0 t := hcausal t u 0 fun s hst ↦ by
        rcases eq_or_lt_of_le hst with rfl | hlt
        · exact hu_t
        · exact (ih s hlt (hlt.le.trans htT)).1
      simpa using heq0
    by_cases htE : t ∈ E
    · ext r
      let r' : Fin n := Fin.castLE hkn r
      have hr'_val : r'.val = r.val := rfl
      let d : ℤ := (t : ℤ) - (r.val : ℤ)
      let c : Fin n → F := diagonalCodeword σ d u
      have hc_mem : c ∈ C := diagonalCodeword_mem hmem d u
      have hcr_eq : u t r = c r' := by
        have h1 := diagonalCodeword_apply_eq_diagonalEmbed σ d u (i := r')
          (by dsimp only [d, r', Fin.val_castLE]; omega)
        rw [show (d + (r'.val : ℤ)).toNat = t by dsimp only [d, r', Fin.val_castLE]; omega,
          hsys_pkt t u r] at h1
        exact h1.symm
      rw [Pi.zero_apply, hcr_eq]
      have hc_lt : ∀ i : Fin n, i.val < r.val → c i = 0 := fun i hi_lt ↦ by
        by_cases hd_i : 0 ≤ d + (i.val : ℤ)
        · have hs_lt : (d + (i.val : ℤ)).toNat < t := by dsimp only [d] at hd_i ⊢; omega
          rw [show c i = diagonalCodeword σ d u i from rfl,
            diagonalCodeword_apply_eq_diagonalEmbed σ d u hd_i,
            (ih _ hs_lt (hs_lt.le.trans htT)).2, Pi.zero_apply]
        · push Not at hd_i
          have hi_eq : i = Fin.castLE hkn ⟨i.val, hi_lt.trans r.isLt⟩ := Fin.ext rfl
          rw [show c i = diagonalCodeword σ d u i from rfl, hi_eq]
          exact diagonalCodeword_apply_castLE_of_lt hsys u hd_i
      have hc_obs : ∀ i : Fin n, r.val ≤ i.val → t + (i.val - r.val) ≤ t + τ →
          t + (i.val - r.val) ∉ E → c i = 0 := fun i hri hle_τ hnotE ↦ by
        rw [show c i = diagonalCodeword σ d u i from rfl,
          diagonalCodeword_apply_eq_diagonalEmbed σ d u (by dsimp only [d]; omega),
          show (d + (i.val : ℤ)).toNat = t + (i.val - r.val) by dsimp only [d]; omega,
          hobs (t + (i.val - r.val)) (by omega) hnotE, Pi.zero_apply]
      rcases hE.burst_subset_Ico_of_mem htE with hburst | hcard
      · by_cases hr_δ : r.val < b - a
        · refine (hC.b1 r' hr_δ).eq_zero hc_mem fun i hiS ↦ ?_
          rcases hiS with hi_lt | ⟨hi_ge, hi_le⟩
          · exact hc_lt i hi_lt
          · refine hc_obs i (by omega) (by omega) fun hmemE ↦ ?_
            rcases hburst ⟨hmemE, Nat.le_add_right t _, by omega⟩ with ⟨_, hlt_b⟩; omega
        · have hb2 := hC.b2 r'.val (by omega) (by have := r.isLt; omega)
          have hc0 : c = 0 := hb2.eq_zero hc_mem fun i hiA ↦ by
            by_cases hi_lt : i.val < r.val
            · exact hc_lt i hi_lt
            · have hi_ge : r.val + b ≤ i.val := by
                simp only [Set.mem_ofPred_eq, hr'_val] at hiA; omega
              have hle_τ : t + (i.val - r.val) ≤ t + τ := by have := i.isLt; omega
              refine hc_obs i (by omega) hle_τ fun hmemE ↦ ?_
              rcases hburst ⟨hmemE, Nat.le_add_right t _, hle_τ⟩ with ⟨_, hlt_b⟩; omega
          rw [hc0, Pi.zero_apply]
      · by_cases hr_δ : r.val < b - a
        · let A : Set (Fin n) :=
            {i : Fin n | r.val ≤ i.val ∧ i.val ≤ r.val + τ ∧ t + (i.val - r.val) ∈ E}
          have hr'A : r' ∈ A := ⟨le_rfl, Nat.le_add_right r.val τ, by simpa [r'] using htE⟩
          have hA_card : A.ncard ≤ a := ncard_erasedDiag_le hcard fun _ hi ↦ hi
          refine (hC.r1 r' hr_δ A hr'A (fun _ hi ↦ ⟨hi.1, hi.2.1⟩) hA_card).eq_zero hc_mem ?_
          intro i ⟨hi_le, hi_notA⟩
          by_cases hi_lt : i.val < r.val
          · exact hc_lt i hi_lt
          · exact hc_obs i (by omega) (by omega) fun hE' ↦ hi_notA ⟨by omega, hi_le, hE'⟩
        · let A : Set (Fin n) := {i : Fin n | r.val ≤ i.val ∧ t + (i.val - r.val) ∈ E}
          have hA_card : A.ncard ≤ a := ncard_erasedDiag_le hcard fun i hi ↦
            ⟨hi.1, by have := i.isLt; omega, hi.2⟩
          have hc0 : c = 0 := (hC.r2 A (fun i hi ↦ by have := hi.1; omega) hA_card).eq_zero
            hc_mem fun i hi_notA ↦ by
              by_cases hi_lt : i.val < r.val
              · exact hc_lt i hi_lt
              · have := i.isLt
                exact hc_obs i (by omega) (by omega) fun hE' ↦ hi_notA ⟨by omega, hE'⟩
          rw [hc0, Pi.zero_apply]
    · have henc0 : diagonalEmbed σ u t = diagonalEmbed σ 0 t := by
        simpa using hobs t (by omega) htE
      simpa using hsys_pkt.msg_eq_of_enc_eq henc0

/-- **Krishnan–Shukla–Kumar Diagonal-Embedding Sufficiency Theorem** (`IsRateOptimalStreamingCode`
form for any systematic scalar encoder into `C`). -/
theorem isRateOptimalStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable
    {F : Type*} [Field F] {a b τ k n : ℕ} {hkn : k ≤ n} {C : TauCeti.LinearCode F (Fin n)}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)} (hab : a ≤ b) (hbτ : b ≤ τ)
    (hn : n = τ + 1 + (b - a)) (hk : k = τ + 1 - a)
    (hC : IsScalarStreamingRecoverable a b τ C) (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i) :
    IsRateOptimalStreamingCode a b τ (diagonalEmbed σ) := by
  refine isRateOptimalStreamingCode_of_streamingCode (by omega) (by omega) ?_
    (isStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable hab hn hk hC hmem hsys)
  rw [show τ + 1 - a + b = n by omega, hk, Nat.mul_comm]

/-- **Krishnan–Shukla–Kumar Sufficiency** (`IsStreamingCode` form) via `systematicScalarEncoder`. -/
theorem isStreamingCode_diagonalEmbed_systematicScalarEncoder {F : Type*} [Field F]
    {a b τ k n : ℕ} (hab : a ≤ b) (hbτ : b ≤ τ) (hn : n = τ + 1 + (b - a))
    (hk : k = τ + 1 - a) {C : TauCeti.LinearCode F (Fin n)} (hdim : k ≤ Module.finrank F C)
    (hC : IsScalarStreamingRecoverable a b τ C) :
    IsStreamingCode a b τ (diagonalEmbed (systematicScalarEncoder (by omega : k ≤ n) hdim
      (hC.b2.isSubsetRecoverableFromCompl_ge hab hbτ hn hk))) :=
  isStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable hab hn hk hC
    (systematicScalarEncoder_mem _ _ _) (systematicScalarEncoder_apply_castLE _ _ _)

/-- **Krishnan–Shukla–Kumar Sufficiency** (`IsRateOptimalStreamingCode` form) via
`systematicScalarEncoder`. -/
theorem isRateOptimalStreamingCode_diagonalEmbed_systematicScalarEncoder {F : Type*} [Field F]
    {a b τ k n : ℕ} (hab : a ≤ b) (hbτ : b ≤ τ) (hn : n = τ + 1 + (b - a))
    (hk : k = τ + 1 - a) {C : TauCeti.LinearCode F (Fin n)} (hdim : k ≤ Module.finrank F C)
    (hC : IsScalarStreamingRecoverable a b τ C) :
    IsRateOptimalStreamingCode a b τ (diagonalEmbed (systematicScalarEncoder (by omega : k ≤ n)
      hdim (hC.b2.isSubsetRecoverableFromCompl_ge hab hbτ hn hk))) :=
  isRateOptimalStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable hab hbτ hn hk hC
    (systematicScalarEncoder_mem _ _ _) (systematicScalarEncoder_apply_castLE _ _ _)

/-- Specialization of `isStreamingCode_diagonalEmbed_systematicScalarEncoder` directly to
`C : TauCeti.LinearCode F (Fin (τ + 1 + (b - a)))`. -/
theorem isStreamingCode_diagonalEmbed_systematicScalarEncoder_sub {F : Type*} [Field F]
    {a b τ : ℕ} (hab : a ≤ b) (hbτ : b ≤ τ)
    {C : TauCeti.LinearCode F (Fin (τ + 1 + (b - a)))}
    (hdim : τ + 1 - a ≤ Module.finrank F C) (hC : IsScalarStreamingRecoverable a b τ C) :
    IsStreamingCode a b τ (diagonalEmbed (systematicScalarEncoder
      (by omega : τ + 1 - a ≤ τ + 1 + (b - a)) hdim
      (hC.b2.isSubsetRecoverableFromCompl_ge hab hbτ rfl rfl))) :=
  isStreamingCode_diagonalEmbed_systematicScalarEncoder hab hbτ rfl rfl hdim hC

/-- Specialization of `isRateOptimalStreamingCode_diagonalEmbed_systematicScalarEncoder` directly to
`C : TauCeti.LinearCode F (Fin (τ + 1 + (b - a)))`. -/
theorem isRateOptimalStreamingCode_diagonalEmbed_systematicScalarEncoder_sub {F : Type*} [Field F]
    {a b τ : ℕ} (hab : a ≤ b) (hbτ : b ≤ τ)
    {C : TauCeti.LinearCode F (Fin (τ + 1 + (b - a)))}
    (hdim : τ + 1 - a ≤ Module.finrank F C) (hC : IsScalarStreamingRecoverable a b τ C) :
    IsRateOptimalStreamingCode a b τ (diagonalEmbed (systematicScalarEncoder
      (by omega : τ + 1 - a ≤ τ + 1 + (b - a)) hdim
      (hC.b2.isSubsetRecoverableFromCompl_ge hab hbτ rfl rfl))) :=
  isRateOptimalStreamingCode_diagonalEmbed_systematicScalarEncoder hab hbτ rfl rfl hdim hC

/-- Diagonal-embedding packet encoder canonically attached to any parity-check matrix
`H : Matrix (Fin b) (Fin (τ + 1 + (b - a))) F` satisfying property B2. -/
noncomputable def checkedByStreamingEncoder {F : Type*} [Field F] {a b τ : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) (H : Matrix (Fin b) (Fin (τ + 1 + (b - a))) F)
    (hb2 : IsScalarRecoveryB2 a b τ H.checkedBy) :
    (ℕ → Fin (τ + 1 - a) → F) →ₗ[F] (ℕ → Fin (τ + 1 + (b - a)) → F) :=
  diagonalEmbed (systematicScalarEncoder (by omega : τ + 1 - a ≤ τ + 1 + (b - a))
    (by have hsub := sub_le_finrank_checkedBy H; omega)
    (hb2.isSubsetRecoverableFromCompl_ge hab hbτ rfl rfl))

/-- Explicit unfolding equation for `checkedByStreamingEncoder`. -/
theorem checkedByStreamingEncoder_def {F : Type*} [Field F] {a b τ : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) (H : Matrix (Fin b) (Fin (τ + 1 + (b - a))) F)
    (hb2 : IsScalarRecoveryB2 a b τ H.checkedBy) :
    checkedByStreamingEncoder hab hbτ H hb2 =
      diagonalEmbed (systematicScalarEncoder (by omega : τ + 1 - a ≤ τ + 1 + (b - a))
        (by have hsub := sub_le_finrank_checkedBy H; omega)
        (hb2.isSubsetRecoverableFromCompl_ge hab hbτ rfl rfl)) := by rfl

/-- Causality of `checkedByStreamingEncoder`. -/
theorem isCausalPacketEncoder_checkedByStreamingEncoder {F : Type*} [Field F] {a b τ : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) (H : Matrix (Fin b) (Fin (τ + 1 + (b - a))) F)
    (hb2 : IsScalarRecoveryB2 a b τ H.checkedBy) :
    IsCausalPacketEncoder (checkedByStreamingEncoder hab hbτ H hb2) :=
  isCausalPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _)

/-- Systematicity of `checkedByStreamingEncoder`. -/
theorem isSystematicPacketEncoder_checkedByStreamingEncoder {F : Type*} [Field F] {a b τ : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) (H : Matrix (Fin b) (Fin (τ + 1 + (b - a))) F)
    (hb2 : IsScalarRecoveryB2 a b τ H.checkedBy) :
    IsSystematicPacketEncoder (by omega : τ + 1 - a ≤ τ + 1 + (b - a))
      (checkedByStreamingEncoder hab hbτ H hb2) :=
  isSystematicPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _)

/-- **Parity-check Krishnan–Shukla–Kumar Sufficiency** (`IsStreamingCode` form). -/
theorem isStreamingCode_checkedByStreamingEncoder {F : Type*} [Field F] {a b τ : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) {H : Matrix (Fin b) (Fin (τ + 1 + (b - a))) F}
    (hH : IsScalarStreamingRecoverable a b τ H.checkedBy) :
    IsStreamingCode a b τ (checkedByStreamingEncoder hab hbτ H hH.b2) :=
  isStreamingCode_diagonalEmbed_systematicScalarEncoder_sub hab hbτ _ hH

/-- **Parity-check Krishnan–Shukla–Kumar Sufficiency** (`IsRateOptimalStreamingCode` form). -/
theorem isRateOptimalStreamingCode_checkedByStreamingEncoder {F : Type*} [Field F] {a b τ : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) {H : Matrix (Fin b) (Fin (τ + 1 + (b - a))) F}
    (hH : IsScalarStreamingRecoverable a b τ H.checkedBy) :
    IsRateOptimalStreamingCode a b τ (checkedByStreamingEncoder hab hbτ H hH.b2) :=
  isRateOptimalStreamingCode_diagonalEmbed_systematicScalarEncoder_sub hab hbτ _ hH

/-- Existential form of parity-check Krishnan–Shukla–Kumar sufficiency producing a causal,
systematic, `F`-linear, rate-optimal `(a, b, τ)` streaming code from `H`. -/
theorem exists_rateOptimalStreamingCode_of_checkedBy {F : Type*} [Field F] {a b τ : ℕ}
    (hab : a ≤ b) (hbτ : b ≤ τ) {H : Matrix (Fin b) (Fin (τ + 1 + (b - a))) F}
    (hH : IsScalarStreamingRecoverable a b τ H.checkedBy) :
    ∃ enc : (ℕ → Fin (τ + 1 - a) → F) →ₗ[F] (ℕ → Fin (τ + 1 + (b - a)) → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (by omega : τ + 1 - a ≤ τ + 1 + (b - a)) enc ∧
      IsRateOptimalStreamingCode a b τ enc :=
  ⟨checkedByStreamingEncoder hab hbτ H hH.b2,
   isCausalPacketEncoder_checkedByStreamingEncoder hab hbτ H hH.b2,
   isSystematicPacketEncoder_checkedByStreamingEncoder hab hbτ H hH.b2,
   isRateOptimalStreamingCode_checkedByStreamingEncoder hab hbτ hH⟩

end KrishnanShuklaKumar

/-! ### 6. Equal burst-and-random regime `a = b` and concrete `(1, 2, 2)` witness -/

section EqualBurstRandom

/-- Reindexed `a × (τ + 1)` systematic parity-check matrix `[I_a | M]` when `a ≤ τ`. -/
def eqBurstParityCheck {F : Type*} [Zero F] [One F] {a τ : ℕ} (haτ : a ≤ τ)
    (M : Matrix (Fin a) (Fin (τ + 1 - a)) F) : Matrix (Fin a) (Fin (τ + 1)) F :=
  (PaperLib.Matrix.systematicParityCheck M).submatrix id (finCongr (by omega)).symm

/-- Explicit unfolding equation for `eqBurstParityCheck`. -/
theorem eqBurstParityCheck_def {F : Type*} [Zero F] [One F] {a τ : ℕ} (haτ : a ≤ τ)
    (M : Matrix (Fin a) (Fin (τ + 1 - a)) F) :
    eqBurstParityCheck haτ M =
      (PaperLib.Matrix.systematicParityCheck M).submatrix id (finCongr (by omega)).symm := by rfl

section Field

variable {F : Type*} [Field F] {a τ : ℕ}

/-- Every subset of at most `a` coordinates in `(eqBurstParityCheck haτ M).checkedBy` is recoverable
from its complement when `M` is totally nonsingular. -/
theorem isSubsetRecoverableFromCompl_checkedBy_eqBurstParityCheck (haτ : a ≤ τ)
    {M : Matrix (Fin a) (Fin (τ + 1 - a)) F} (hM : PaperLib.Matrix.IsTotallyNonsingular M)
    {s : Set (Fin (τ + 1))} (hs : s.ncard ≤ a) :
    IsSubsetRecoverableFromCompl (eqBurstParityCheck haτ M).checkedBy s := by
  rw [isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
  let e : Fin (a + (τ + 1 - a)) ≃ Fin (τ + 1) := finCongr (by omega)
  have hli := PaperLib.Matrix.linearIndepOn_col_systematicParityCheck hM
    (s := e.symm '' s) (by rwa [Set.ncard_image_of_injective s e.symm.injective])
  exact hli.comp_of_image e.symm.injective.injOn

/-- Scalar `(a, a, τ)` streaming recoverability of `(eqBurstParityCheck haτ M).checkedBy`. -/
theorem isScalarStreamingRecoverable_checkedBy_eqBurstParityCheck (haτ : a ≤ τ)
    {M : Matrix (Fin a) (Fin (τ + 1 - a)) F} (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    IsScalarStreamingRecoverable a a τ (eqBurstParityCheck haτ M).checkedBy := by
  refine ⟨isScalarRecoveryB1_of_le le_rfl _, isScalarRecoveryR1_of_le le_rfl _, ?_, fun _ _ hc ↦
    isSubsetRecoverableFromCompl_checkedBy_eqBurstParityCheck haτ hM hc⟩
  intro t _ ht
  refine isSubsetRecoverableFromCompl_checkedBy_eqBurstParityCheck haτ hM ?_
  rw [ncard_Ico_fin_eq (by omega)]

/-- Explicit `F`-linear diagonal-embedding `(a, a, τ)` streaming encoder from totally nonsingular
`M : Matrix (Fin a) (Fin (τ + 1 - a)) F`. -/
noncomputable def eqBurstStreamingEncoder (haτ : a ≤ τ) {M : Matrix (Fin a) (Fin (τ + 1 - a)) F}
    (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    (ℕ → Fin (τ + 1 - a) → F) →ₗ[F] (ℕ → Fin (τ + 1) → F) :=
  let hrec := isScalarStreamingRecoverable_checkedBy_eqBurstParityCheck haτ hM
  diagonalEmbed (systematicScalarEncoder (Nat.sub_le (τ + 1) a)
    (sub_le_finrank_checkedBy (eqBurstParityCheck haτ M))
    (hrec.b2.isSubsetRecoverableFromCompl_ge le_rfl haτ (by omega) rfl))

/-- Explicit unfolding equation for `eqBurstStreamingEncoder`. -/
theorem eqBurstStreamingEncoder_def (haτ : a ≤ τ) {M : Matrix (Fin a) (Fin (τ + 1 - a)) F}
    (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    eqBurstStreamingEncoder haτ hM =
      let hrec := isScalarStreamingRecoverable_checkedBy_eqBurstParityCheck haτ hM
      diagonalEmbed (systematicScalarEncoder (Nat.sub_le (τ + 1) a)
        (sub_le_finrank_checkedBy (eqBurstParityCheck haτ M))
        (hrec.b2.isSubsetRecoverableFromCompl_ge le_rfl haτ (by omega) rfl)) := by rfl

/-- Causality of `eqBurstStreamingEncoder`. -/
theorem isCausalPacketEncoder_eqBurstStreamingEncoder (haτ : a ≤ τ)
    {M : Matrix (Fin a) (Fin (τ + 1 - a)) F} (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    IsCausalPacketEncoder (eqBurstStreamingEncoder haτ hM) :=
  isCausalPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _)

/-- Systematicity of `eqBurstStreamingEncoder`. -/
theorem isSystematicPacketEncoder_eqBurstStreamingEncoder (haτ : a ≤ τ)
    {M : Matrix (Fin a) (Fin (τ + 1 - a)) F} (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    IsSystematicPacketEncoder (Nat.sub_le (τ + 1) a) (eqBurstStreamingEncoder haτ hM) :=
  isSystematicPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _)

/-- Rate optimality of `eqBurstStreamingEncoder` as an `(a, a, τ)` streaming code. -/
theorem isRateOptimalStreamingCode_eqBurstStreamingEncoder (haτ : a ≤ τ)
    {M : Matrix (Fin a) (Fin (τ + 1 - a)) F} (hM : PaperLib.Matrix.IsTotallyNonsingular M) :
    IsRateOptimalStreamingCode a a τ (eqBurstStreamingEncoder haτ hM) :=
  isRateOptimalStreamingCode_diagonalEmbed_systematicScalarEncoder le_rfl haτ (by omega) rfl _
    (isScalarStreamingRecoverable_checkedBy_eqBurstParityCheck haτ hM)

end Field

private lemma nonempty_fin_embedding_of_le_enatCard {α : Type*} {n : ℕ}
    (h : (n : ENat) ≤ ENat.card α) : Nonempty (Fin n ↪ α) := by
  rcases finite_or_infinite α with _ | _
  · let _ := Fintype.ofFinite α
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at h
    exact ⟨(Fin.castLEEmb h).trans (Fintype.equivFin α).symm.toEmbedding⟩
  · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding α)⟩

/-- **Equal Burst-and-Random Regime `a = b` Corollary** (arbitrary field): over any field `F` with
`a ≤ τ` and `(τ : ENat) ≤ ENat.card F`, there exists an explicit `F`-linear, causal, systematic,
rate-optimal `(a, a, τ)` streaming code `(ℕ → Fin (τ + 1 - a) → F) →ₗ[F] (ℕ → Fin (τ + 1) → F)`. -/
theorem exists_explicit_rateOptimalStreamingCode_eq_burst_of_le_enatCard
    {F : Type*} [Field F] {a τ : ℕ} (haτ : a ≤ τ) (hcard : (τ : ENat) ≤ ENat.card F) :
    ∃ enc : (ℕ → Fin (τ + 1 - a) → F) →ₗ[F] (ℕ → Fin (τ + 1) → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (by omega : τ + 1 - a ≤ τ + 1) enc ∧
      IsRateOptimalStreamingCode a a τ enc := by
  obtain ⟨emb⟩ := nonempty_fin_embedding_of_le_enatCard hcard
  let emb' : Fin (a + (τ - a)) ↪ F := (finCongr (by omega)).toEmbedding.trans emb
  have hM : PaperLib.Matrix.IsTotallyNonsingular
      ((PaperLib.Matrix.explicitSuperregularMatrix emb').reindex (Equiv.refl (Fin a))
        (finCongr (by omega : (τ - a) + 1 = τ + 1 - a))) :=
    (PaperLib.Matrix.isTotallyNonsingular_explicitSuperregularMatrix emb').reindex _ _
  exact ⟨eqBurstStreamingEncoder haτ hM, isCausalPacketEncoder_eqBurstStreamingEncoder haτ hM,
    isSystematicPacketEncoder_eqBurstStreamingEncoder haτ hM,
    isRateOptimalStreamingCode_eqBurstStreamingEncoder haτ hM⟩

/-- **Equal Burst-and-Random Regime `a = b` Corollary**: over any finite field `F` with `a ≤ τ` and
`τ ≤ Nat.card F`, there exists an explicit `F`-linear, causal, systematic, rate-optimal `(a, a, τ)`
streaming code `(ℕ → Fin (τ + 1 - a) → F) →ₗ[F] (ℕ → Fin (τ + 1) → F)`. -/
theorem exists_explicit_rateOptimalStreamingCode_eq_burst {F : Type*} [Field F] [Finite F]
    {a τ : ℕ} (haτ : a ≤ τ) (hcard : τ ≤ Nat.card F) :
    ∃ enc : (ℕ → Fin (τ + 1 - a) → F) →ₗ[F] (ℕ → Fin (τ + 1) → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (Nat.sub_le (τ + 1) a) enc ∧
      IsRateOptimalStreamingCode a a τ enc := by
  obtain ⟨_, hM⟩ := PaperLib.Matrix.exists_explicitSuperregularMatrix_of_le_natCard (F := F)
    (r := a) (m := τ + 1 - a) (by omega) (by omega)
  exact ⟨eqBurstStreamingEncoder haτ hM, isCausalPacketEncoder_eqBurstStreamingEncoder haτ hM,
    isSystematicPacketEncoder_eqBurstStreamingEncoder haτ hM,
    isRateOptimalStreamingCode_eqBurstStreamingEncoder haτ hM⟩

end EqualBurstRandom

section OneTwoTwoWitness

/-- The optimal streaming rate `streamingOptRate 1 2 2` equals `1 / 2`. -/
@[simp]
theorem streamingOptRate_one_two_two : streamingOptRate 1 2 2 = 1 / 2 := by
  norm_num [streamingOptRate_def]

/-- Concrete `2 × 4` parity-check matrix `![![1, 0, 1, 0], ![1, 1, 1, 1]]` for `(1, 2, 2)`. -/
def oneTwoTwoParityCheck (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 4) F :=
  Matrix.of ![![1, 0, 1, 0], ![1, 1, 1, 1]]

/-- Explicit unfolding equation for `oneTwoTwoParityCheck`. -/
theorem oneTwoTwoParityCheck_def (F : Type*) [Zero F] [One F] :
    oneTwoTwoParityCheck F = Matrix.of ![![1, 0, 1, 0], ![1, 1, 1, 1]] := by rfl

/-- Codeword characterization `c ∈ (oneTwoTwoParityCheck F).checkedBy ↔ c 2 = -c 0 ∧ c 3 = -c 1`. -/
theorem mem_checkedBy_oneTwoTwoParityCheck_iff {F : Type*} [Field F] {c : Fin 4 → F} :
    c ∈ (oneTwoTwoParityCheck F).checkedBy ↔ c 2 = -c 0 ∧ c 3 = -c 1 := by
  rw [Matrix.mem_checkedBy_iff]
  constructor
  · intro h
    have h0 : c 0 + c 2 = 0 := by
      simpa [oneTwoTwoParityCheck, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congr_fun h 0
    have hc2 : c 2 = -c 0 := eq_neg_of_add_eq_zero_right h0
    have h1 : c 0 + c 1 + (c 2 + c 3) = 0 := by
      have h1' := congr_fun h 1
      simpa [oneTwoTwoParityCheck, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc]
        using h1'
    refine ⟨hc2, eq_neg_of_add_eq_zero_right ?_⟩
    rw [hc2] at h1
    calc c 1 + c 3 = c 0 + c 1 + (-c 0 + c 3) := by ring
      _ = 0 := h1
  · rintro ⟨hc2, hc3⟩; ext r
    fin_cases r <;>
      simp [oneTwoTwoParityCheck, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hc2, hc3]

/-- Property `IsScalarRecoveryB1 1 2 2` for `(oneTwoTwoParityCheck F).checkedBy`. -/
theorem isScalarRecoveryB1_oneTwoTwoParityCheck (F : Type*) [Field F] :
    IsScalarRecoveryB1 1 2 2 (oneTwoTwoParityCheck F).checkedBy := by
  intro j hj; obtain rfl : j = 0 := Fin.ext (by omega)
  rw [isCoordRecoverableFrom_iff_ker]; intro c hc hS
  obtain ⟨hc2, _⟩ := mem_checkedBy_oneTwoTwoParityCheck_iff.mp hc
  have h2 : c 2 = 0 := hS 2 (Or.inr ⟨by decide, by decide⟩)
  exact neg_eq_zero.mp (hc2.symm.trans h2)

/-- Property `IsScalarRecoveryR1 1 2 2` for `(oneTwoTwoParityCheck F).checkedBy`. -/
theorem isScalarRecoveryR1_oneTwoTwoParityCheck (F : Type*) [Field F] :
    IsScalarRecoveryR1 1 2 2 (oneTwoTwoParityCheck F).checkedBy := by
  intro j hj A hjA _ hcard; obtain rfl : j = 0 := Fin.ext (by omega)
  rw [isCoordRecoverableFrom_iff_ker]; intro c hc hS
  obtain ⟨hc2, _⟩ := mem_checkedBy_oneTwoTwoParityCheck_iff.mp hc
  have h2 : c 2 = 0 := hS 2 ⟨by decide, fun h2A ↦ by
    have h20 := (Set.ncard_le_one_iff A.toFinite).mp hcard h2A hjA; revert h20; decide⟩
  exact neg_eq_zero.mp (hc2.symm.trans h2)

/-- Property `IsScalarRecoveryB2 1 2 2` for `(oneTwoTwoParityCheck F).checkedBy`. -/
theorem isScalarRecoveryB2_oneTwoTwoParityCheck (F : Type*) [Field F] :
    IsScalarRecoveryB2 1 2 2 (oneTwoTwoParityCheck F).checkedBy := by
  intro t ht1 ht2
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;>
    · refine isSubsetRecoverableFromCompl_checkedBy_Ico_of_det_ne_zero (by decide) ?_
      rw [Matrix.det_fin_two]; simp [oneTwoTwoParityCheck]

/-- Property `IsScalarRecoveryR2 1 2 2` for `(oneTwoTwoParityCheck F).checkedBy`. -/
theorem isScalarRecoveryR2_oneTwoTwoParityCheck (F : Type*) [Field F] :
    IsScalarRecoveryR2 1 2 2 (oneTwoTwoParityCheck F).checkedBy := by
  intro A hA hcard
  rcases (Set.ncard_le_one_iff_eq A.toFinite).mp hcard with rfl | ⟨x, rfl⟩
  · exact isSubsetRecoverableFromCompl_empty _
  · rw [isSubsetRecoverableFromCompl_iff_ker]; intro c hc hcompl
    obtain ⟨hc2, hc3⟩ := mem_checkedBy_oneTwoTwoParityCheck_iff.mp hc
    have hx_ge : 1 ≤ x.val := hA x (Set.mem_singleton x)
    have hc0 : c 0 = 0 := hcompl 0 fun h0 ↦ by
      have : (0 : Fin 4).val = x.val := congr_arg Fin.val (Set.mem_singleton_iff.mp h0); omega
    have hc2_zero : c 2 = 0 := by rw [hc2, hc0, neg_zero]
    have hx_cases : x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp at hx_ge ⊢
    rcases hx_cases with rfl | rfl | rfl
    · have hc3_zero : c 3 = 0 := hcompl 3 (by decide)
      have hc1_zero : c 1 = 0 := neg_eq_zero.mp (hc3.symm.trans hc3_zero)
      ext i; fin_cases i <;> assumption
    · have hc1_zero : c 1 = 0 := hcompl 1 (by decide)
      have hc3_zero : c 3 = 0 := by rw [hc3, hc1_zero, neg_zero]
      ext i; fin_cases i <;> assumption
    · have hc1_zero : c 1 = 0 := hcompl 1 (by decide)
      have hc3_zero : c 3 = 0 := by rw [hc3, hc1_zero, neg_zero]
      ext i; fin_cases i <;> assumption

/-- Joint non-vacuity witness (`0 < a < b ≤ τ`): `(oneTwoTwoParityCheck F).checkedBy` satisfies
`IsScalarStreamingRecoverable 1 2 2` over every field `F`. -/
theorem isScalarStreamingRecoverable_oneTwoTwoParityCheck (F : Type*) [Field F] :
    IsScalarStreamingRecoverable 1 2 2 (oneTwoTwoParityCheck F).checkedBy :=
  ⟨isScalarRecoveryB1_oneTwoTwoParityCheck F, isScalarRecoveryR1_oneTwoTwoParityCheck F,
   isScalarRecoveryB2_oneTwoTwoParityCheck F, isScalarRecoveryR2_oneTwoTwoParityCheck F⟩

/-- Separation from MDS codes: `{0, 2}` is not recoverable from `{1, 3}` in
`(oneTwoTwoParityCheck F).checkedBy`. -/
theorem not_isSubsetRecoverableFromCompl_oneTwoTwoParityCheck_zero_two (F : Type*) [Field F] :
    ¬ IsSubsetRecoverableFromCompl (oneTwoTwoParityCheck F).checkedBy {0, 2} := by
  intro h
  have hc_mem : (![1, 0, -1, 0] : Fin 4 → F) ∈ (oneTwoTwoParityCheck F).checkedBy :=
    mem_checkedBy_oneTwoTwoParityCheck_iff.mpr ⟨by simp, by simp⟩
  have hc0 : (![1, 0, -1, 0] : Fin 4 → F) = 0 := h.eq_zero hc_mem fun i hi ↦ by
    fin_cases i <;> simp at hi ⊢
  exact one_ne_zero (congr_fun hc0 0)

/-- Explicit systematic `[4, 2]` scalar encoder `m ↦ ![m 0, m 1, -m 0, -m 1]`. -/
@[expose] def oneTwoTwoScalarEncoder (F : Type*) [Ring F] : (Fin 2 → F) →ₗ[F] (Fin 4 → F) where
  toFun m := ![m 0, m 1, -m 0, -m 1]
  map_add' m₁ m₂ := by ext i; fin_cases i <;> simp <;> abel
  map_smul' c m := by ext i; fin_cases i <;> simp

/-- Explicit unfolding equation for `oneTwoTwoScalarEncoder`. -/
theorem oneTwoTwoScalarEncoder_def (F : Type*) [Ring F] :
    oneTwoTwoScalarEncoder F =
      { toFun := fun m ↦ ![m 0, m 1, -m 0, -m 1]
        map_add' := (oneTwoTwoScalarEncoder F).map_add'
        map_smul' := (oneTwoTwoScalarEncoder F).map_smul' } := by rfl

@[simp]
theorem oneTwoTwoScalarEncoder_apply (F : Type*) [Ring F] (m : Fin 2 → F) :
    oneTwoTwoScalarEncoder F m = ![m 0, m 1, -m 0, -m 1] := by rfl

/-- Membership of `oneTwoTwoScalarEncoder F m` in `(oneTwoTwoParityCheck F).checkedBy`. -/
theorem oneTwoTwoScalarEncoder_mem (F : Type*) [Field F] (m : Fin 2 → F) :
    oneTwoTwoScalarEncoder F m ∈ (oneTwoTwoParityCheck F).checkedBy :=
  mem_checkedBy_oneTwoTwoParityCheck_iff.mpr ⟨rfl, rfl⟩

/-- `oneTwoTwoScalarEncoder F` fixes the first `2` coordinates. -/
theorem oneTwoTwoScalarEncoder_apply_castLE (F : Type*) [Ring F] (m : Fin 2 → F) (i : Fin 2) :
    oneTwoTwoScalarEncoder F m (Fin.castLE (by decide : 2 ≤ 4) i) = m i := by
  fin_cases i <;> rfl

/-- Equality of `oneTwoTwoScalarEncoder F` with `systematicScalarEncoder`. -/
theorem oneTwoTwoScalarEncoder_eq_systematicScalarEncoder (F : Type*) [Field F] :
    oneTwoTwoScalarEncoder F =
      systematicScalarEncoder (by decide : 2 ≤ 4)
        (sub_le_finrank_checkedBy (oneTwoTwoParityCheck F))
        ((isScalarRecoveryB2_oneTwoTwoParityCheck F).isSubsetRecoverableFromCompl_ge
          (by decide) (by decide) rfl rfl) :=
  eq_systematicScalarEncoder_linearMap _ _ _ (oneTwoTwoScalarEncoder_mem F)
    (oneTwoTwoScalarEncoder_apply_castLE F)

/-- Concrete `(a, b, τ) = (1, 2, 2)` diagonal-embedding packet encoder over any ring `F`. -/
def oneTwoTwoStreamingEncoder (F : Type*) [Ring F] : (ℕ → Fin 2 → F) →ₗ[F] (ℕ → Fin 4 → F) :=
  diagonalEmbed (oneTwoTwoScalarEncoder F)

/-- Explicit unfolding equation for `oneTwoTwoStreamingEncoder`. -/
theorem oneTwoTwoStreamingEncoder_def (F : Type*) [Ring F] :
    oneTwoTwoStreamingEncoder F = diagonalEmbed (oneTwoTwoScalarEncoder F) := by rfl

/-- Explicit packet-evaluation formula for `oneTwoTwoStreamingEncoder F u t` over any ring `F`. -/
@[simp]
theorem oneTwoTwoStreamingEncoder_apply (F : Type*) [Ring F] (u : ℕ → Fin 2 → F) (t : ℕ) :
    oneTwoTwoStreamingEncoder F u t =
      ![u t 0, u t 1, if 2 ≤ t then -u (t - 2) 0 else 0, if 2 ≤ t then -u (t - 2) 1 else 0] := by
  ext r; fin_cases r
  · simp [oneTwoTwoStreamingEncoder_def]
  · simp [oneTwoTwoStreamingEncoder_def]
  · by_cases ht : 2 ≤ t
    · simp [oneTwoTwoStreamingEncoder_def, ht, show ((t : ℤ) - 2).toNat = t - 2 by omega]
    · simp [oneTwoTwoStreamingEncoder_def, ht, diagonalMsg_apply]
  · by_cases ht : 2 ≤ t
    · simp [oneTwoTwoStreamingEncoder_def, ht, show 0 ≤ (t : ℤ) - 3 + 1 by omega,
        show ((t : ℤ) - 3 + 1).toNat = t - 2 by omega]
    · simp [oneTwoTwoStreamingEncoder_def, ht, diagonalMsg_apply,
        show ¬ 0 ≤ (t : ℤ) - 3 + 1 by omega]

/-- Causality of `oneTwoTwoStreamingEncoder F`. -/
theorem isCausalPacketEncoder_oneTwoTwoStreamingEncoder (F : Type*) [Ring F] :
    IsCausalPacketEncoder (oneTwoTwoStreamingEncoder F) :=
  isCausalPacketEncoder_diagonalEmbed (oneTwoTwoScalarEncoder_apply_castLE F)

/-- Systematicity of `oneTwoTwoStreamingEncoder F`. -/
theorem isSystematicPacketEncoder_oneTwoTwoStreamingEncoder (F : Type*) [Ring F] :
    IsSystematicPacketEncoder (by decide : 2 ≤ 4) (oneTwoTwoStreamingEncoder F) :=
  isSystematicPacketEncoder_diagonalEmbed (oneTwoTwoScalarEncoder_apply_castLE F)

/-- `oneTwoTwoStreamingEncoder F` is a `(1, 2, 2)` streaming code over every field `F`. -/
theorem isStreamingCode_oneTwoTwoStreamingEncoder (F : Type*) [Field F] :
    IsStreamingCode 1 2 2 (oneTwoTwoStreamingEncoder F) :=
  isStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable (by decide) rfl rfl
    (isScalarStreamingRecoverable_oneTwoTwoParityCheck F) (oneTwoTwoScalarEncoder_mem F)
    (oneTwoTwoScalarEncoder_apply_castLE F)

/-- `oneTwoTwoStreamingEncoder F` is a rate-optimal `(1, 2, 2)` streaming code of rate `1 / 2` over
every field `F`. -/
theorem isRateOptimalStreamingCode_oneTwoTwoStreamingEncoder (F : Type*) [Field F] :
    IsRateOptimalStreamingCode 1 2 2 (oneTwoTwoStreamingEncoder F) :=
  isRateOptimalStreamingCode_diagonalEmbed_of_isScalarStreamingRecoverable (by decide) (by decide)
    rfl rfl (isScalarStreamingRecoverable_oneTwoTwoParityCheck F) (oneTwoTwoScalarEncoder_mem F)
    (oneTwoTwoScalarEncoder_apply_castLE F)

end OneTwoTwoWitness

end PaperLib.InformationTheory
