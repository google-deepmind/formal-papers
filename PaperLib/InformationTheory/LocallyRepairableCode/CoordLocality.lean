module

public import PaperLib.InformationTheory.GeneralizedHammingWeight.WeiDuality
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Init
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Coordinate $(r, \delta)$-Locality, Local Parity Subcodes, and Systematic Parity Rank

This module develops $(r, \delta)$ coordinate locality, $(r, \delta)_i$ information locality, and
$(r, \delta)_a$ all-symbol locality for linear codes, the dual shortened-code and parity-check
submatrix characterization of locality, support-increment bounds for local parity subcodes, and the
systematic parity-rank lemma.

## Main declarations

* `TauCeti.localityBound`, `TauCeti.localityBound_def`, `TauCeti.ceil_rat_div_eq`: the
  minimum-distance upper bound $n - k + 1 - (\lceil k / r \rceil - 1)(\delta - 1)$.
* `TauCeti.HasCoordLocality`, `TauCeti.HasInfoLocalityOn`, `TauCeti.HasInfoLocality`,
  `TauCeti.HasAllSymbolLocality`: coordinate locality $(r, \delta)$, information locality
  $(r, \delta)_i$, and all-symbol locality $(r, \delta)_a$.
* `TauCeti.localParitySubcode`, `TauCeti.hasCoordLocality_iff_exists_parityCheck_submatrix`,
  `TauCeti.ncard_diff_subcodeSupport_le_finrank_sup_sub`: local parity subcode $V_S \le C^{\perp}$,
  parity-check column-independence equivalence, and support-increment bound.
* `TauCeti.finrank_puncture_compl_eq_and_le_ncard_sub_of_isInformationSet`,
  `TauCeti.rank_submatrix_compl_eq_and_le_ncard_sub_of_isInformationSet`: systematic parity-rank
  identities.
-/

public section

open scoped Matrix

namespace TauCeti

/-! ### Ceiling-division helper and the locality distance bound -/

section LocalityBound

/-- Rational ceiling $\lceil k / r \rceil$ equals integer ceiling division `(k + r - 1) / r` for
every `k : ℕ` and `1 ≤ r`. -/
@[simp, grind =]
theorem ceil_rat_div_eq (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ⌈(k : ℚ) / (r : ℚ)⌉₊ = (k + r - 1) / r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlt : r - 1 < r := by omega
    simp [Nat.div_eq_of_lt hlt]
  · have hm_pos : 0 < (k + r - 1) / r := Nat.div_pos (by omega) (by omega)
    have hdiv_mod : r * ((k + r - 1) / r) + (k + r - 1) % r = k + r - 1 :=
      Nat.div_add_mod (k + r - 1) r
    have hmod_lt : (k + r - 1) % r < r := Nat.mod_lt _ (by omega)
    have hcomm : r * ((k + r - 1) / r) = ((k + r - 1) / r) * r := Nat.mul_comm _ _
    have hstep : ((k + r - 1) / r - 1) * r + r = ((k + r - 1) / r) * r := by
      calc
        ((k + r - 1) / r - 1) * r + r = ((k + r - 1) / r - 1 + 1) * r := by ring
        _ = ((k + r - 1) / r) * r := by rw [Nat.sub_add_cancel hm_pos]
    have hlow_nat : ((k + r - 1) / r - 1) * r < k := by omega
    have hhigh_nat : k ≤ ((k + r - 1) / r) * r := by omega
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    rw [Nat.ceil_eq_iff hm_pos.ne']
    exact ⟨(lt_div_iff₀ hr_pos).mpr (by exact_mod_cast hlow_nat),
      (div_le_iff₀ hr_pos).mpr (by exact_mod_cast hhigh_nat)⟩

/-- Minimum-distance upper bound $n - k + 1 - (\lceil k / r \rceil - 1)(\delta - 1)$ for linear
codes of length $n$, dimension $k$, and locality $(r, \delta)$. -/
def localityBound (n k r δ : ℕ) : ℕ :=
  n - k + 1 - (⌈(k : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1)

/-- Defining equation for `localityBound`. -/
theorem localityBound_def (n k r δ : ℕ) :
    localityBound n k r δ = n - k + 1 - (⌈(k : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1) := by
  rfl

/-- Integer-division form of `localityBound` when `1 ≤ r`. -/
theorem localityBound_eq_nat_div (n k : ℕ) {r : ℕ} (hr : 1 ≤ r) (δ : ℕ) :
    localityBound n k r δ = n - k + 1 - ((k + r - 1) / r - 1) * (δ - 1) := by
  rw [localityBound_def, ceil_rat_div_eq k hr]

/-- At $\delta = 2$, `localityBound` specializes to Gopalan's $(r, d)$ bound
$n - k - \lceil k / r \rceil + 2$ whenever $1 \le k$, $1 \le r$, and
$\lceil k / r \rceil - 1 \le n - k$. -/
theorem localityBound_two_eq (n k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hlen : ⌈(k : ℚ) / (r : ℚ)⌉₊ - 1 ≤ n - k) :
    localityBound n k r 2 = n - k + 2 - ⌈(k : ℚ) / (r : ℚ)⌉₊ := by
  have hpos : 1 ≤ ⌈(k : ℚ) / (r : ℚ)⌉₊ := by
    rw [ceil_rat_div_eq k hr]
    exact Nat.div_pos (by omega) (by omega)
  rw [localityBound_def]
  omega

end LocalityBound

/-! ### Coordinate locality, information locality, and all-symbol locality -/

section LocalityDefs

variable {F ι κ : Type*} [Field F]

/-- Coordinate $i \in \iota$ of a linear code $C \le (\iota \to F)$ has **locality $(r, \delta)$**
if there exists a finite coordinate subset $S \subseteq \iota$ containing $i$ of cardinality at most
$r + \delta - 1$ such that $C|_S$ has minimum Hamming distance at least $\delta$. -/
def HasCoordLocality [DecidableEq F] (C : LinearCode F ι) (i : ι) (r δ : ℕ) : Prop :=
  ∃ S : Finset ι, i ∈ S ∧ S.card ≤ r + δ - 1 ∧
    δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist

/-- Defining equivalence for `HasCoordLocality`. -/
theorem hasCoordLocality_def [DecidableEq F] (C : LinearCode F ι) (i : ι) (r δ : ℕ) :
    HasCoordLocality C i r δ ↔
      ∃ S : Finset ι, i ∈ S ∧ S.card ≤ r + δ - 1 ∧
        δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist := by
  rfl

/-- Simp characterization of `HasCoordLocality`. -/
@[simp, grind =]
theorem hasCoordLocality_iff [DecidableEq F] {C : LinearCode F ι} {i : ι} {r δ : ℕ} :
    HasCoordLocality C i r δ ↔
      ∃ S : Finset ι, i ∈ S ∧ S.card ≤ r + δ - 1 ∧
        δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist := by
  rfl

/-- `C` has **information locality $(r, \delta)$ on $I$** if $I$ is an information set of $C$ and
every coordinate $i \in I$ has locality $(r, \delta)$ in $C$. -/
def HasInfoLocalityOn [DecidableEq F] (C : LinearCode F ι) (I : Set ι) (r δ : ℕ) : Prop :=
  IsInformationSet C I ∧ ∀ i ∈ I, HasCoordLocality C i r δ

/-- Defining equivalence for `HasInfoLocalityOn`. -/
theorem hasInfoLocalityOn_def [DecidableEq F] (C : LinearCode F ι) (I : Set ι) (r δ : ℕ) :
    HasInfoLocalityOn C I r δ ↔ IsInformationSet C I ∧ ∀ i ∈ I, HasCoordLocality C i r δ := by
  rfl

/-- Simp characterization of `HasInfoLocalityOn`. -/
@[simp, grind =]
theorem hasInfoLocalityOn_iff [DecidableEq F] {C : LinearCode F ι} {I : Set ι} {r δ : ℕ} :
    HasInfoLocalityOn C I r δ ↔ IsInformationSet C I ∧ ∀ i ∈ I, HasCoordLocality C i r δ := by
  rfl

/-- A linear code $C$ has **information locality $(r, \delta)$** (`(r, δ)_i` code) if it admits an
information set $I$ on which every message coordinate has locality $(r, \delta)$. -/
def HasInfoLocality [DecidableEq F] (C : LinearCode F ι) (r δ : ℕ) : Prop :=
  ∃ I : Set ι, HasInfoLocalityOn C I r δ

/-- Defining equivalence for `HasInfoLocality`. -/
theorem hasInfoLocality_def [DecidableEq F] (C : LinearCode F ι) (r δ : ℕ) :
    HasInfoLocality C r δ ↔ ∃ I : Set ι, HasInfoLocalityOn C I r δ := by
  rfl

/-- Simp characterization of `HasInfoLocality`. -/
@[simp, grind =]
theorem hasInfoLocality_iff [DecidableEq F] {C : LinearCode F ι} {r δ : ℕ} :
    HasInfoLocality C r δ ↔
      ∃ I : Set ι, IsInformationSet C I ∧ ∀ i ∈ I, HasCoordLocality C i r δ := by
  simp [hasInfoLocality_def]

/-- A linear code $C$ has **all-symbol locality $(r, \delta)$** (`(r, δ)_a` code) if every
coordinate $i \in \iota$ has locality $(r, \delta)$. -/
def HasAllSymbolLocality [DecidableEq F] (C : LinearCode F ι) (r δ : ℕ) : Prop :=
  ∀ i : ι, HasCoordLocality C i r δ

/-- Defining equivalence for `HasAllSymbolLocality`. -/
theorem hasAllSymbolLocality_def [DecidableEq F] (C : LinearCode F ι) (r δ : ℕ) :
    HasAllSymbolLocality C r δ ↔ ∀ i : ι, HasCoordLocality C i r δ := by
  rfl

/-- Simp characterization of `HasAllSymbolLocality`. -/
@[simp, grind =]
theorem hasAllSymbolLocality_iff [DecidableEq F] {C : LinearCode F ι} {r δ : ℕ} :
    HasAllSymbolLocality C r δ ↔ ∀ i : ι, HasCoordLocality C i r δ := by
  rfl

/-- Every code with all-symbol locality $(r, \delta)$ on a finite coordinate set also has
information locality $(r, \delta)$. -/
theorem HasAllSymbolLocality.hasInfoLocality [Finite ι] [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (h : HasAllSymbolLocality C r δ) :
    HasInfoLocality C r δ := by
  let _ := Fintype.ofFinite ι
  obtain ⟨I, _, hI⟩ := exists_isInformationSet C
  exact ⟨I, hI, fun i _ ↦ h i⟩

/-- Coordinate locality transfers across a coordinate equivalence `e : κ ≃ ι`. -/
theorem HasCoordLocality.reindex [DecidableEq F] {C : LinearCode F ι} {i : ι} {r δ : ℕ}
    (h : HasCoordLocality C i r δ) (e : κ ≃ ι) :
    HasCoordLocality (TauCeti.reindex C e) (e.symm i) r δ := by
  rcases h with ⟨S, hiS, hScard, hdist⟩
  let S' : Finset κ := S.map e.symm.toEmbedding
  have hiS' : e.symm i ∈ S' := Finset.mem_map.mpr ⟨i, hiS, rfl⟩
  have hS'card : S'.card ≤ r + δ - 1 := by simpa [S'] using hScard
  let eSub : ↥(S' : Set κ) ≃ ↥(S : Set ι) :=
    { toFun := fun x ↦ ⟨e x.val, by
        rcases Finset.mem_map.mp (Finset.mem_coe.mp x.property) with ⟨a, ha, hax⟩
        dsimp only [Equiv.toEmbedding_apply] at hax
        rw [← hax, e.apply_symm_apply]
        exact Finset.mem_coe.mpr ha⟩
      invFun := fun y ↦ ⟨e.symm y.val, Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨y.val, Finset.mem_coe.mp y.property, rfl⟩)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  have hpunc : puncture (TauCeti.reindex C e) (S' : Set κ) =
      TauCeti.reindex (puncture C (S : Set ι)) eSub := by
    ext z
    simp only [mem_puncture, mem_reindex]
    constructor
    · rintro ⟨w, ⟨x, hxC, hxw⟩, hwz⟩
      refine ⟨(S : Set ι).domRestrict x, ⟨x, hxC, fun _ ↦ rfl⟩, fun j ↦ ?_⟩
      simpa [Set.domRestrict, eSub, hxw j.val] using hwz j
    · rintro ⟨y, ⟨x, hxC, hxy⟩, hyz⟩
      refine ⟨x ∘ e, ⟨x, hxC, fun _ ↦ rfl⟩, fun j ↦ ?_⟩
      exact (hxy (eSub j)).trans (hyz j)
  refine ⟨S', hiS', hS'card, ?_⟩
  rw [hpunc, hammingMinDist_reindex]
  exact hdist

/-- Information locality is invariant under coordinate equivalences `e : κ ≃ ι`. -/
theorem hasInfoLocality_reindex_iff [DecidableEq F] {C : LinearCode F ι} (e : κ ≃ ι)
    {r δ : ℕ} :
    HasInfoLocality (TauCeti.reindex C e) r δ ↔ HasInfoLocality C r δ := by
  constructor
  · rintro ⟨I', hI', hloc'⟩
    refine ⟨e.symm ⁻¹' I', ?_, fun i hi ↦ ?_⟩
    · have hre := hI'.reindex e.symm
      rwa [reindex_reindex, Equiv.symm_trans_self, reindex_refl] at hre
    · have h1 := (hloc' (e.symm i) hi).reindex e.symm
      simpa [reindex_reindex] using h1
  · rintro ⟨I, hI, hloc⟩
    refine ⟨e ⁻¹' I, hI.reindex e, fun j hj ↦ ?_⟩
    simpa using (hloc (e j) hj).reindex e

/-- All-symbol locality is invariant under coordinate equivalences `e : κ ≃ ι`. -/
theorem hasAllSymbolLocality_reindex_iff [DecidableEq F] {C : LinearCode F ι} (e : κ ≃ ι)
    {r δ : ℕ} :
    HasAllSymbolLocality (TauCeti.reindex C e) r δ ↔ HasAllSymbolLocality C r δ := by
  constructor
  · intro h i
    have h1 := (h (e.symm i)).reindex e.symm
    simpa [reindex_reindex] using h1
  · intro h j
    simpa using (h (e j)).reindex e

end LocalityDefs

/-! ### Local parity subcodes and parity-check submatrix characterization -/

section LocalParitySubcode

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The local parity subcode $V_S = C^{\perp} \cap \{v \mid \forall j \notin S,\ v_j = 0\} \le
C^{\perp}$ consisting of dual codewords supported inside $S$. -/
def localParitySubcode (C : LinearCode F ι) (S : Set ι) : LinearCode F ι :=
  Submodule.euclideanDual C ⊓ Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule F F)

/-- Defining equation for `localParitySubcode`. -/
theorem localParitySubcode_def (C : LinearCode F ι) (S : Set ι) :
    localParitySubcode C S =
      Submodule.euclideanDual C ⊓ Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule F F) := by
  rfl

/-- Membership in `localParitySubcode C S`. -/
@[simp, grind =]
theorem mem_localParitySubcode {C : LinearCode F ι} {S : Set ι} {v : ι → F} :
    v ∈ localParitySubcode C S ↔ v ∈ Submodule.euclideanDual C ∧ ∀ j ∉ S, v j = 0 := by
  simp [localParitySubcode_def, Submodule.mem_pi]

/-- `localParitySubcode C S` is a subcode of `Submodule.euclideanDual C`. -/
theorem localParitySubcode_le_euclideanDual (C : LinearCode F ι) (S : Set ι) :
    localParitySubcode C S ≤ Submodule.euclideanDual C :=
  inf_le_left

/-- Every codeword in `localParitySubcode C S` is supported inside `S`. -/
theorem subcodeSupport_localParitySubcode_subset (C : LinearCode F ι) (S : Set ι) :
    subcodeSupport (localParitySubcode C S) ⊆ S :=
  subcodeSupport_subset_iff.mpr fun _ hv j hjS ↦ (mem_localParitySubcode.mp hv).2 j hjS

/-- The dimension of `localParitySubcode C S` equals `finrank F (shorten C.euclideanDual S)`. -/
theorem finrank_localParitySubcode (C : LinearCode F ι) (S : Set ι) :
    Module.finrank F (localParitySubcode C S) =
      Module.finrank F (shorten (Submodule.euclideanDual C) S) :=
  (finrank_shorten_eq (Submodule.euclideanDual C) S).symm

/-- If `1 ≤ δ ≤ (puncture C S).hammingMinDist`, then `puncture C S ≠ ⊥`. -/
theorem puncture_ne_bot_of_le_hammingMinDist {κ : Type*} [DecidableEq F] {C : LinearCode F κ}
    {S : Finset κ} {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hdist : δ ≤ (puncture C (S : Set κ) : Set (↥(S : Set κ) → F)).hammingMinDist) :
    puncture C (S : Set κ) ≠ ⊥ := by
  intro hbot
  have h0 : (puncture C (S : Set κ) : Set (↥(S : Set κ) → F)).hammingMinDist = 0 := by
    rw [hbot]
    exact Set.hammingMinDist_eq_zero_of_subsingleton (by simp)
  omega

/-- Dimension lower bound $\delta - 1 \le \dim_F(V_S)$ when $\mathrm{d}_{\min}(C|_S) \ge \delta \ge
1$. -/
theorem sub_one_le_finrank_localParitySubcode [DecidableEq F]
    {C : LinearCode F ι} {S : Finset ι} {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hdist : δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist) :
    δ - 1 ≤ Module.finrank F (localParitySubcode C (S : Set ι)) := by
  have hne := puncture_ne_bot_of_le_hammingMinDist hδ1 hdist
  have hsing := finrank_add_hammingMinDist_le_card_add_one hne
  have hdual := Submodule.finrank_add_finrank_euclideanDual (puncture C (S : Set ι))
  rw [euclideanDual_puncture (S : Set ι) C, ← finrank_localParitySubcode] at hdual
  omega

/-- When $2 \le \delta \le \mathrm{d}_{\min}(C|_S)$, `localParitySubcode C S` has exact support
`S`. -/
theorem subcodeSupport_localParitySubcode_eq [DecidableEq F]
    {C : LinearCode F ι} {S : Finset ι} {δ : ℕ} (hδ2 : 2 ≤ δ)
    (hdist : δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist) :
    subcodeSupport (localParitySubcode C (S : Set ι)) = (S : Set ι) := by
  apply Set.Subset.antisymm (subcodeSupport_localParitySubcode_subset C (S : Set ι))
  intro j hjS
  by_contra hj_not
  classical
  let j₀ : ↥(S : Set ι) := ⟨j, hjS⟩
  let u : ↥(S : Set ι) → F := Pi.single j₀ 1
  have hu_mem_punc : u ∈ puncture C (S : Set ι) := by
    rw [← Submodule.euclideanDual_euclideanDual (puncture C (S : Set ι)),
      euclideanDual_puncture (S : Set ι) C, Submodule.mem_euclideanDual]
    intro y hy
    rcases mem_shorten.mp hy with ⟨v, hvC, hv0, hvy⟩
    have hv_loc : v ∈ localParitySubcode C (S : Set ι) := mem_localParitySubcode.mpr ⟨hvC, hv0⟩
    have hvj : v j = 0 := by
      by_contra hne
      exact hj_not (mem_subcodeSupport.mpr ⟨v, hv_loc, hne⟩)
    have hyj : y j₀ = 0 := (hvy j₀).symm.trans hvj
    simp [u, hyj]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 : u j₀ = 0 := congrFun h0 j₀
    simp [u] at h1
  have hnorm : hammingNorm u = 1 := by
    have hflt : (Finset.univ.filter fun x : ↥(S : Set ι) ↦ u x ≠ 0) = {j₀} := by
      ext x
      simp [u, Pi.single_apply, eq_comm]
    change (Finset.univ.filter fun x : ↥(S : Set ι) ↦ u x ≠ 0).card = 1
    rw [hflt, Finset.card_singleton]
  have hle := Set.hammingMinDist_le_hammingNorm (puncture C (S : Set ι)).zero_mem hu_mem_punc hu_ne
  omega

/-- Dual parity-check submatrix characterization of $(r, \delta)$ coordinate locality ($2 \le
\delta$): coordinate $i$ has locality $(r, \delta)$ iff there exist $S \subseteq \iota$ with
$i \in S$ and $|S| \le r + \delta - 1$, $1 \le \nu < |S|$ ($\nu \le n - k$), and a rank-$\nu$
matrix $H_i$ generating `localParitySubcode C S` with support $S$ whose columns in $S$ are
$(\delta - 1)$-wise linearly independent. -/
theorem hasCoordLocality_iff_exists_parityCheck_submatrix [DecidableEq F]
    {C : LinearCode F ι} {i : ι} {r δ : ℕ} (hδ2 : 2 ≤ δ) :
    HasCoordLocality C i r δ ↔
      ∃ S : Finset ι, i ∈ S ∧ S.card ≤ r + δ - 1 ∧
        ∃ ν : ℕ, 1 ≤ ν ∧ ν < S.card ∧ ν ≤ Fintype.card ι - Module.finrank F C ∧
          ∃ H : Matrix (Fin ν) ι F,
            Matrix.rank H = ν ∧ H.generatedBy = localParitySubcode C (S : Set ι) ∧
            subcodeSupport H.generatedBy = (S : Set ι) ∧
            ∀ T : Set ↥(S : Set ι), T.ncard ≤ δ - 1 →
              LinearIndepOn F (H.submatrix id (Subtype.val : ↥(S : Set ι) → ι)).col T := by
  constructor
  · rintro ⟨S, hiS, hScard, hdist⟩
    let V : LinearCode F ι := localParitySubcode C (S : Set ι)
    let ν : ℕ := Module.finrank F V
    have hpunc_ne := puncture_ne_bot_of_le_hammingMinDist (by omega : 1 ≤ δ) hdist
    have _ : Nontrivial (puncture C (S : Set ι)) := Submodule.nontrivial_iff_ne_bot.mpr hpunc_ne
    have hpunc_pos : 1 ≤ Module.finrank F (puncture C (S : Set ι)) := Module.finrank_pos
    have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (puncture C (S : Set ι))
    rw [euclideanDual_puncture (S : Set ι) C, ← finrank_localParitySubcode] at hdual_dim
    have hcard_coe : Fintype.card ↥(S : Set ι) = S.card := Fintype.card_coe S
    have hν1 : 1 ≤ ν := by
      have hle := sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ) hdist
      dsimp only [ν, V]
      omega
    have hν_lt : ν < S.card := by
      dsimp only [ν, V]
      omega
    have hν_le : ν ≤ Fintype.card ι - Module.finrank F C := by
      have hle : ν ≤ Module.finrank F (Submodule.euclideanDual C) :=
        Submodule.finrank_mono (localParitySubcode_le_euclideanDual C (S : Set ι))
      have hsum := Submodule.finrank_add_finrank_euclideanDual C
      omega
    let b : Module.Basis (Fin ν) F V := Module.finBasis F V
    let H : Matrix (Fin ν) ι F := Matrix.of fun a ↦ (b a : ι → F)
    have hH_gen : H.generatedBy = V :=
      (LinearCode.isGeneratorMatrix_def V H).mp (LinearCode.isGeneratorMatrix_of_basis b)
    have hH_rank : Matrix.rank H = ν := by rw [← Matrix.finrank_generatedBy, hH_gen]
    have hH_supp : subcodeSupport H.generatedBy = (S : Set ι) := by
      rw [hH_gen]
      exact subcodeSupport_localParitySubcode_eq hδ2 hdist
    let HS : Matrix (Fin ν) ↥(S : Set ι) F := H.submatrix id Subtype.val
    have hHS_pc : (puncture C (S : Set ι)).IsParityCheckMatrix HS := by
      rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
        LinearCode.isGeneratorMatrix_def, euclideanDual_puncture (S : Set ι) C]
      ext y
      rw [Matrix.mem_generatedBy_iff, mem_shorten]
      constructor
      · rintro ⟨u, rfl⟩
        have hvV : u ᵥ* H ∈ V := by rw [← hH_gen]; exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
        rcases mem_localParitySubcode.mp hvV with ⟨hv_dual, hv0⟩
        exact ⟨u ᵥ* H, hv_dual, hv0, fun j ↦ by simp [HS, Matrix.vecMul, dotProduct]⟩
      · rintro ⟨v, hv_dual, hv0, hvy⟩
        have hvV : v ∈ V := mem_localParitySubcode.mpr ⟨hv_dual, hv0⟩
        rw [← hH_gen, Matrix.mem_generatedBy_iff] at hvV
        rcases hvV with ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        ext j
        simpa [HS, Matrix.vecMul, dotProduct] using hvy j
    have hcol := (LinearCode.le_hammingMinDist_iff_linearIndepOn_col hpunc_ne hHS_pc
      (by omega : 1 ≤ δ)).mp hdist
    exact ⟨S, hiS, hScard, ν, hν1, hν_lt, hν_le, H, hH_rank, hH_gen, hH_supp,
      fun T hT ↦ hcol T (by omega)⟩
  · rintro ⟨S, hiS, hScard, ν, _, hν_lt, _, H, hH_rank, hH_gen, _, hcol⟩
    refine ⟨S, hiS, hScard, ?_⟩
    let HS : Matrix (Fin ν) ↥(S : Set ι) F := H.submatrix id Subtype.val
    have hHS_pc : (puncture C (S : Set ι)).IsParityCheckMatrix HS := by
      rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
        LinearCode.isGeneratorMatrix_def, euclideanDual_puncture (S : Set ι) C]
      ext y
      rw [Matrix.mem_generatedBy_iff, mem_shorten]
      constructor
      · rintro ⟨u, rfl⟩
        have hvV : u ᵥ* H ∈ localParitySubcode C (S : Set ι) := by
          rw [← hH_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
        rcases mem_localParitySubcode.mp hvV with ⟨hv_dual, hv0⟩
        exact ⟨u ᵥ* H, hv_dual, hv0, fun j ↦ by simp [HS, Matrix.vecMul, dotProduct]⟩
      · rintro ⟨v, hv_dual, hv0, hvy⟩
        have hvV : v ∈ localParitySubcode C (S : Set ι) := mem_localParitySubcode.mpr ⟨hv_dual, hv0⟩
        rw [← hH_gen, Matrix.mem_generatedBy_iff] at hvV
        rcases hvV with ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        ext j
        simpa [HS, Matrix.vecMul, dotProduct] using hvy j
    have hV_dim : Module.finrank F (localParitySubcode C (S : Set ι)) = ν := by
      rw [← hH_gen, Matrix.finrank_generatedBy, hH_rank]
    have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (puncture C (S : Set ι))
    rw [euclideanDual_puncture (S : Set ι) C, ← finrank_localParitySubcode, hV_dim] at hdual_dim
    have hcard_coe : Fintype.card ↥(S : Set ι) = S.card := Fintype.card_coe S
    have hpunc_pos : 0 < Module.finrank F (puncture C (S : Set ι)) := by omega
    have hpunc_ne : puncture C (S : Set ι) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpunc_pos
      omega
    exact (LinearCode.le_hammingMinDist_iff_linearIndepOn_col hpunc_ne hHS_pc
      (by omega : 1 ≤ δ)).mpr fun T hT ↦ hcol T (by omega)

/-- Support-increment vs dimension-increment inequality: if $\mathrm{d}_{\min}(C|_S) \ge \delta \ge
2$ and $W$ is any linear code with $\dim(W + V_S) - \dim(W) \le \delta - 2$, then
$|S \setminus \mathrm{Supp}(W)| \le \dim(W + V_S) - \dim(W)$. -/
theorem ncard_diff_subcodeSupport_le_finrank_sup_sub [DecidableEq F]
    {C : LinearCode F ι} {S : Finset ι} {δ : ℕ} (hδ2 : 2 ≤ δ)
    (hdist : δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist)
    (W : LinearCode F ι)
    (hinc : Module.finrank F (W ⊔ localParitySubcode C (S : Set ι) : LinearCode F ι) -
      Module.finrank F W ≤ δ - 2) :
    ((S : Set ι) \ subcodeSupport W).ncard ≤
      Module.finrank F (W ⊔ localParitySubcode C (S : Set ι) : LinearCode F ι) -
        Module.finrank F W := by
  classical
  let V : LinearCode F ι := localParitySubcode C (S : Set ι)
  have hsmall : ∀ T : Set ι, T ⊆ (S : Set ι) → Disjoint T (subcodeSupport W) → T.ncard ≤ δ - 1 →
      T.ncard ≤ Module.finrank F (W ⊔ V : LinearCode F ι) - Module.finrank F W := by
    intro T hTS hdisj hTle
    let T_sub : Set ↥(S : Set ι) := Subtype.val ⁻¹' T
    have hT_sub_card : T_sub.ncard = T.ncard := by
      have himg : Subtype.val '' T_sub = T := by
        ext x
        simp only [Set.mem_image, Subtype.exists]
        exact ⟨fun ⟨a, _, haT, hax⟩ ↦ hax ▸ haT, fun hxT ↦ ⟨x, hTS hxT, hxT, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective T_sub Subtype.val_injective]
    have hsh_bot : shorten (puncture C (S : Set ι)) T_sub = ⊥ := by
      by_contra hne
      have hadd_ne : (shorten (puncture C (S : Set ι)) T_sub).toAddSubgroup ≠ ⊥ := fun h ↦
        hne (Submodule.toAddSubgroup_injective (by simpa using h))
      obtain ⟨z, hz_mem, hz_ne, _⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd_ne
      have hz_sh : z ∈ shorten (puncture C (S : Set ι)) T_sub := hz_mem
      rcases mem_shorten.mp hz_sh with ⟨y, hyP, hy0, hyz⟩
      have hy_ne : y ≠ 0 := fun h0 ↦ hz_ne (funext fun j ↦ (hyz j).symm.trans (by simp [h0]))
      have hy_supp : Function.support y ⊆ T_sub := fun j hj ↦ by
        by_contra hjT
        exact hj (hy0 j hjT)
      have hynorm : hammingNorm y ≤ δ - 1 := by
        rw [hammingNorm_eq_ncard_support]
        exact (Set.ncard_le_ncard hy_supp).trans (hT_sub_card.le.trans hTle)
      have hmin := Set.hammingMinDist_le_hammingNorm (puncture C (S : Set ι)).zero_mem hyP hy_ne
      omega
    have hpunc_top : puncture (shorten (Submodule.euclideanDual C) (S : Set ι)) T_sub = ⊤ := by
      rw [← euclideanDual_puncture (S : Set ι) C, ← euclideanDual_shorten T_sub, hsh_bot,
        Submodule.euclideanDual_bot_eq_top]
    let πT : V →ₗ[F] (T → F) := (LinearMap.funLeft F F (Subtype.val : T → ι)).comp V.subtype
    have hrange_top : LinearMap.range πT = ⊤ := by
      rw [eq_top_iff]
      intro g _
      let g_sub : T_sub → F := fun x ↦ g ⟨x.val.val, x.property⟩
      have hg_mem : g_sub ∈ puncture (shorten (Submodule.euclideanDual C) (S : Set ι)) T_sub := by
        rw [hpunc_top]
        exact Submodule.mem_top
      rcases mem_puncture.mp hg_mem with ⟨y, hy_sh, hyg⟩
      rcases mem_shorten.mp hy_sh with ⟨v, hv_dual, hv0, hvy⟩
      refine ⟨⟨v, mem_localParitySubcode.mpr ⟨hv_dual, hv0⟩⟩, ?_⟩
      ext x
      have hxS : x.val ∈ (S : Set ι) := hTS x.property
      have h1 := hvy ⟨x.val, hxS⟩
      have h2 := hyg ⟨⟨x.val, hxS⟩, x.property⟩
      simpa [πT, LinearMap.funLeft_apply, g_sub] using h1.trans h2
    have hker_ge : (W ⊓ V : LinearCode F ι) ≤ (LinearMap.ker πT).map V.subtype := by
      intro x hx
      refine ⟨⟨x, hx.2⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      ext t
      have ht_not : t.val ∉ subcodeSupport W := Set.disjoint_left.mp hdisj t.property
      by_contra hne
      exact ht_not (mem_subcodeSupport.mpr ⟨x, hx.1, hne⟩)
    have hrn := πT.finrank_range_add_finrank_ker
    rw [hrange_top, finrank_top, Module.finrank_fintype_fun_eq_card] at hrn
    have hTcard_eq : Fintype.card T = T.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have hinf_le : Module.finrank F (W ⊓ V : LinearCode F ι) ≤
        Module.finrank F (LinearMap.ker πT) := by
      refine (Submodule.finrank_mono hker_ge).trans ?_
      rw [Submodule.finrank_map_subtype_eq]
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq (W : Submodule F (ι → F)) V
    omega
  let U : Set ι := (S : Set ι) \ subcodeSupport W
  have hUS : U ⊆ (S : Set ι) := Set.sdiff_subset
  have hUdisj : Disjoint U (subcodeSupport W) := Set.disjoint_sdiff_left
  by_cases hUle : U.ncard ≤ δ - 1
  · exact hsmall U hUS hUdisj hUle
  · push Not at hUle
    have hcard_le : δ - 1 ≤ U.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card']
      omega
    obtain ⟨U₀, hU₀U, hU₀card⟩ := Finset.exists_subset_card_eq hcard_le
    have hU₀_sub : (U₀ : Set ι) ⊆ U := fun x hx ↦
      Set.mem_toFinset.mp (hU₀U (Finset.mem_coe.mp hx))
    have hcontra := hsmall (U₀ : Set ι) (hU₀_sub.trans hUS)
      (Set.disjoint_of_subset_left hU₀_sub hUdisj) (by simpa using hU₀card.le)
    have hcard₀ : ((U₀ : Set ι)).ncard = δ - 1 := by simpa using hU₀card
    dsimp only [V] at hcontra
    omega

end LocalParitySubcode

/-! ### Systematic parity-rank lemma -/

section ParityRank

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Subcode formulation of the systematic parity-rank lemma: if $I$ is an information set of $C$,
$I \subseteq S$, and $P \le C^{\perp}$ is supported in $S$, then puncturing $P$ to $I^{\mathrm{c}}$
preserves dimension and $\dim_F(P) \le |S| - \dim_F(C)$. -/
theorem finrank_puncture_compl_eq_and_le_ncard_sub_of_isInformationSet
    {C P : LinearCode F ι} {I S : Set ι} (hI : IsInformationSet C I) (hIS : I ⊆ S)
    (hPC : P ≤ Submodule.euclideanDual C) (hPS : subcodeSupport P ⊆ S) :
    Module.finrank F (puncture P Iᶜ) = Module.finrank F P ∧
      Module.finrank F P ≤ S.ncard - Module.finrank F C := by
  have hinj : ∀ y ∈ P, (∀ j : ↥Iᶜ, y j = 0) → y = 0 := by
    intro y hyP hy0
    ext i
    by_cases hiI : i ∈ I
    · classical
      obtain ⟨c, hc_eq⟩ := hI.surjective (Pi.single ⟨i, hiI⟩ 1)
      have horth : (c : ι → F) ⬝ᵥ y = 0 :=
        Submodule.mem_euclideanDual.mp (hPC hyP) (c : ι → F) c.property
      have hsum : (c : ι → F) ⬝ᵥ y = y i := by
        simp only [dotProduct]
        have hsub : ∑ m : ι, (c : ι → F) m * y m = ∑ m ∈ I.toFinset, (c : ι → F) m * y m := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hmI ↦ ?_).symm
          have hmIc : m ∈ Iᶜ := fun hm ↦ hmI (Set.mem_toFinset.mpr hm)
          simp [hy0 ⟨m, hmIc⟩]
        rw [hsub, ← Finset.sum_coe_sort I.toFinset]
        have hsingle : ∀ x : I.toFinset,
            (c : ι → F) x.val * y x.val = if x.val = i then y i else 0 := by
          intro x
          have hxI : x.val ∈ I := Set.mem_toFinset.mp x.property
          have hcx : (c : ι → F) x.val = (Pi.single ⟨i, hiI⟩ (1 : F) : I → F) ⟨x.val, hxI⟩ :=
            congrFun hc_eq ⟨x.val, hxI⟩
          rw [hcx, Pi.single_apply]
          by_cases hxi : x.val = i
          · subst hxi; simp
          · have hne : (⟨x.val, hxI⟩ : I) ≠ ⟨i, hiI⟩ := fun h ↦ hxi (congrArg Subtype.val h)
            simp [hne, hxi]
        simp_rw [hsingle]
        have hi_mem : i ∈ I.toFinset := Set.mem_toFinset.mpr hiI
        rw [Finset.sum_eq_single ⟨i, hi_mem⟩]
        · simp
        · intro b _ hb
          have hb_ne : b.val ≠ i := fun h ↦ hb (Subtype.ext h)
          simp [hb_ne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      exact hsum.symm.trans horth
    · exact hy0 ⟨i, hiI⟩
  have hpunc_eq : Module.finrank F (puncture P Iᶜ) = Module.finrank F P :=
    finrank_puncture_eq P Iᶜ hinj
  refine ⟨hpunc_eq, ?_⟩
  let φ : P →ₗ[F] (↥(S \ I) → F) := (LinearMap.funLeft F F (Subtype.val : ↥(S \ I) → ι)).comp
    P.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy_ker
    rw [Submodule.mem_bot]
    apply Subtype.ext
    refine hinj y.val y.property fun j ↦ ?_
    by_cases hjS : j.val ∈ S
    · exact congrFun (LinearMap.mem_ker.mp hy_ker) ⟨j.val, hjS, j.property⟩
    · exact subcodeSupport_subset_iff.mp hPS y.val y.property j.val hjS
  have hle_diff : Module.finrank F P ≤ (S \ I).ncard := by
    classical
    have h1 := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have hcard : Fintype.card ↥(S \ I) = (S \ I).ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  have hI_card : I.ncard = Module.finrank F C := hI.ncard_eq_finrank
  have hdiff_card : (S \ I).ncard = S.ncard - I.ncard := Set.ncard_sdiff hIS
  omega

/-- Matrix formulation of the systematic parity-rank bound: for any rank-$p$ generator matrix $Q$
of a subcode $P \le C^{\perp}$ supported on $S \supseteq I$, its submatrix
$B = Q|_{I^{\mathrm{c}}}$ outside the information set $I$ has full rank $p$ and satisfies
$p \le |S| - \dim_F(C)$. -/
theorem rank_submatrix_compl_eq_and_le_ncard_sub_of_isInformationSet
    {ρ : Type*} [Fintype ρ] {C P : LinearCode F ι} {I S : Set ι}
    {Q : Matrix ρ ι F} (hI : IsInformationSet C I) (hIS : I ⊆ S)
    (hPC : P ≤ Submodule.euclideanDual C) (hPS : subcodeSupport P ⊆ S)
    (hQ : Q.generatedBy = P) :
    Matrix.rank (Q.submatrix id (Subtype.val : ↥Iᶜ → ι)) = Matrix.rank Q ∧
      Matrix.rank Q ≤ S.ncard - Module.finrank F C := by
  have hsub := finrank_puncture_compl_eq_and_le_ncard_sub_of_isInformationSet hI hIS hPC hPS
  have hpunc_gen : (Q.submatrix id (Subtype.val : ↥Iᶜ → ι)).generatedBy = puncture P Iᶜ := by
    rw [← hQ]
    ext y
    simp only [Matrix.mem_generatedBy_iff, mem_puncture]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u ᵥ* Q, ⟨u, rfl⟩, fun j ↦ by simp [Matrix.vecMul, dotProduct]⟩
    · rintro ⟨x, ⟨u, rfl⟩, hxy⟩
      refine ⟨u, ?_⟩
      ext j
      simpa [Matrix.vecMul, dotProduct] using hxy j
  have hrkB : Matrix.rank (Q.submatrix id (Subtype.val : ↥Iᶜ → ι)) =
      Module.finrank F (puncture P Iᶜ) := by
    rw [← Matrix.finrank_generatedBy, hpunc_gen]
  have hrkQ : Matrix.rank Q = Module.finrank F P := by rw [← Matrix.finrank_generatedBy, hQ]
  exact ⟨by rw [hrkB, hrkQ, hsub.1], hrkQ ▸ hsub.2⟩

end ParityRank

end TauCeti
