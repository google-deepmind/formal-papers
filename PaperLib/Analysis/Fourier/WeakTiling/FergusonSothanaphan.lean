module

public import PaperLib.Analysis.Fourier.WeakTiling.Elementary
import Mathlib.FieldTheory.Finite.Basic

/-!
# Ferguson--Sothanaphan Spectral Non-Tiling Sets in $(\mathbb{Z}/p\mathbb{Z})^d$

Constructive proof that for every odd prime $p$ and every integer $d \ge 4$, the elementary
abelian group $(\mathbb{Z}/p\mathbb{Z})^d$ (`Fin d → ZMod p`) is not pd-flat, via the
$2p$-element spectral non-tiling subset of Ferguson and Sothanaphan
(*Discrete Math.* **343** (2020), no. 1, 111507).

Given a non-square $\beta \in \mathbb{Z}/p\mathbb{Z}$ (which always exists when $p \ne 2$),
define $A, S \subseteq (\mathbb{Z}/p\mathbb{Z})^4$ by
$$A \coloneqq \{(0, x, 0, x^2) : x \in \mathbb{Z}/p\mathbb{Z}\} \cup
  \{(1, 0, y, \beta y^2) : y \in \mathbb{Z}/p\mathbb{Z}\},$$
$$S \coloneqq \{(4^{-1}(1 - \beta^{-1})u^2, u, u, 0) : u \in \mathbb{Z}/p\mathbb{Z}\} \cup
  \{(4^{-1}(\beta - 1)v^2, v, \beta v, 1) : v \in \mathbb{Z}/p\mathbb{Z}\}.$$
Then $|A| = |S| = 2p$, the image of $S$ under `ZMod.stdAddCharVec` is a character spectrum of
$A$ (by character orthogonality, completing the square in $\mathbb{Z}/p\mathbb{Z}$, and the
cancellation $\sum_z \zeta_p^{z^2} + \sum_w \zeta_p^{\beta w^2} = 0$ over squares and
non-squares), hence $A$ weakly pd-tiles $(\mathbb{Z}/p\mathbb{Z})^4$ while failing to tile it
properly because $2p \nmid p^4$. Direct-summand inheritance of pd-flatness extends the
counterexample from $d = 4$ to all $d \ge 4$.

## Main declarations

* `ZMod.exists_nonsquare_zmod`: existence of a non-square in $\mathbb{Z}/p\mathbb{Z}$ for any
  odd prime $p$.
* `ZMod.fergusonSothanaphanSet`, `ZMod.fergusonSothanaphanFreqSet`,
  `ZMod.fergusonSothanaphanSpectrum`: the $2p$-element subset
  $A \subseteq (\mathbb{Z}/p\mathbb{Z})^4$, its frequency set
  $S \subseteq (\mathbb{Z}/p\mathbb{Z})^4$, and its Pontryagin character spectrum
  $\chi_S \subseteq \widehat{(\mathbb{Z}/p\mathbb{Z})^4}$, together with `_def`,
  `mem_*_iff`, and `card_*` APIs.
* `ZMod.isCharSpectrum_fergusonSothanaphanSet`, `ZMod.isSpectral_fergusonSothanaphanSet`,
  `ZMod.isWeakPdTile_fergusonSothanaphanSet`, `ZMod.not_isAddTile_fergusonSothanaphanSet`:
  spectrality, weak pd-tiling, and non-tiling of $A$.
* `AddCommGroup.not_isPdFlat_zmod_four`, `AddCommGroup.not_isPdFlat_zmod_pow`: non-pd-flatness of
  $(\mathbb{Z}/p\mathbb{Z})^4$ and $(\mathbb{Z}/p\mathbb{Z})^d$ for every odd prime $p$ and
  $d \ge 4$.
* `ZMod.not_isSquare_two_zmodThree`, `ZMod.fergusonSothanaphanSet_zmodThree_witness`,
  `ZMod.not_isCharSpectrum_fergusonSothanaphanSet_zmodThree_one`: concrete `ZMod 3` witnesses
  with non-square $\beta = 2$ and sharpness failure at the square $\beta = 1$.

## References

* Gergely Kiss, Dávid Matolcsi, Máté Matolcsi, Gábor Somlai, *Tiling and weak tiling in
  $(\mathbb{Z}_p)^d$*, arXiv:2212.05513 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace ZMod

section Construction

/-- For every odd prime $p$, there exists a non-square $\beta \in \mathbb{Z}/p\mathbb{Z}$ (which
is automatically nonzero). -/
theorem exists_nonsquare_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ β : ZMod p, ¬ IsSquare β := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  exact FiniteField.exists_nonsquare hchar

private def fsSetBranchOne {p : ℕ} [NeZero p] : Finset (Fin 4 → ZMod p) :=
  Finset.univ.image fun x : ZMod p ↦ ![0, x, 0, x ^ 2]

private def fsSetBranchTwo {p : ℕ} [NeZero p] (β : ZMod p) : Finset (Fin 4 → ZMod p) :=
  Finset.univ.image fun y : ZMod p ↦ ![1, 0, y, β * y ^ 2]

/-- The Ferguson--Sothanaphan subset
$A = \{(0, x, 0, x^2) : x \in \mathbb{Z}/p\mathbb{Z}\} \cup
\{(1, 0, y, \beta y^2) : y \in \mathbb{Z}/p\mathbb{Z}\}$ of $(\mathbb{Z}/p\mathbb{Z})^4$. -/
def fergusonSothanaphanSet {p : ℕ} [NeZero p] (β : ZMod p) : Finset (Fin 4 → ZMod p) :=
  (Finset.univ.image fun x : ZMod p ↦ ![0, x, 0, x ^ 2]) ∪
    (Finset.univ.image fun y : ZMod p ↦ ![1, 0, y, β * y ^ 2])

/-- Definitional formula for `ZMod.fergusonSothanaphanSet`. -/
theorem fergusonSothanaphanSet_def {p : ℕ} [NeZero p] (β : ZMod p) :
    fergusonSothanaphanSet β =
      (Finset.univ.image fun x : ZMod p ↦ ![0, x, 0, x ^ 2]) ∪
        (Finset.univ.image fun y : ZMod p ↦ ![1, 0, y, β * y ^ 2]) := by
  rfl

/-- Membership characterization for `ZMod.fergusonSothanaphanSet`. -/
@[simp, grind =]
theorem mem_fergusonSothanaphanSet_iff {p : ℕ} [NeZero p] (β : ZMod p)
    (z : Fin 4 → ZMod p) :
    z ∈ fergusonSothanaphanSet β ↔
      (∃ x : ZMod p, ![0, x, 0, x ^ 2] = z) ∨
        (∃ y : ZMod p, ![1, 0, y, β * y ^ 2] = z) := by
  simp [fergusonSothanaphanSet]

private def fsFreqBranchOne {p : ℕ} [NeZero p] (β : ZMod p) : Finset (Fin 4 → ZMod p) :=
  Finset.univ.image fun u : ZMod p ↦ ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2, u, u, 0]

private def fsFreqBranchTwo {p : ℕ} [NeZero p] (β : ZMod p) : Finset (Fin 4 → ZMod p) :=
  Finset.univ.image fun v : ZMod p ↦ ![(4 : ZMod p)⁻¹ * (β - 1) * v ^ 2, v, β * v, 1]

/-- The frequency set $S \subseteq (\mathbb{Z}/p\mathbb{Z})^4$ indexing the spectrum of
`ZMod.fergusonSothanaphanSet`, given by
$\{(4^{-1}(1 - \beta^{-1})u^2, u, u, 0)\} \cup \{(4^{-1}(\beta - 1)v^2, v, \beta v, 1)\}$. -/
def fergusonSothanaphanFreqSet {p : ℕ} [NeZero p] (β : ZMod p) : Finset (Fin 4 → ZMod p) :=
  (Finset.univ.image fun u : ZMod p ↦ ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2, u, u, 0]) ∪
    (Finset.univ.image fun v : ZMod p ↦ ![(4 : ZMod p)⁻¹ * (β - 1) * v ^ 2, v, β * v, 1])

/-- Definitional formula for `ZMod.fergusonSothanaphanFreqSet`. -/
theorem fergusonSothanaphanFreqSet_def {p : ℕ} [NeZero p] (β : ZMod p) :
    fergusonSothanaphanFreqSet β =
      (Finset.univ.image fun u : ZMod p ↦ ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2, u, u, 0]) ∪
        (Finset.univ.image fun v : ZMod p ↦
          ![(4 : ZMod p)⁻¹ * (β - 1) * v ^ 2, v, β * v, 1]) := by
  rfl

/-- Membership characterization for `ZMod.fergusonSothanaphanFreqSet`. -/
@[simp, grind =]
theorem mem_fergusonSothanaphanFreqSet_iff {p : ℕ} [NeZero p] (β : ZMod p)
    (t : Fin 4 → ZMod p) :
    t ∈ fergusonSothanaphanFreqSet β ↔
      (∃ u : ZMod p, ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2, u, u, 0] = t) ∨
        (∃ v : ZMod p, ![(4 : ZMod p)⁻¹ * (β - 1) * v ^ 2, v, β * v, 1] = t) := by
  simp [fergusonSothanaphanFreqSet]

/-- The Pontryagin character spectrum of `ZMod.fergusonSothanaphanSet` obtained as the image of
`ZMod.fergusonSothanaphanFreqSet` under `ZMod.stdAddCharVec`. -/
noncomputable def fergusonSothanaphanSpectrum {p : ℕ} [NeZero p] (β : ZMod p) :
    Finset (AddChar (Fin 4 → ZMod p) ℂ) :=
  (fergusonSothanaphanFreqSet β).map ⟨stdAddCharVec, stdAddCharVec_injective⟩

/-- Definitional formula for `ZMod.fergusonSothanaphanSpectrum`. -/
theorem fergusonSothanaphanSpectrum_def {p : ℕ} [NeZero p] (β : ZMod p) :
    fergusonSothanaphanSpectrum β =
      (fergusonSothanaphanFreqSet β).map ⟨stdAddCharVec, stdAddCharVec_injective⟩ := by
  rfl

/-- Membership characterization for `ZMod.fergusonSothanaphanSpectrum`. -/
theorem mem_fergusonSothanaphanSpectrum_iff {p : ℕ} [NeZero p] (β : ZMod p)
    (γ : AddChar (Fin 4 → ZMod p) ℂ) :
    γ ∈ fergusonSothanaphanSpectrum β ↔
      ∃ t ∈ fergusonSothanaphanFreqSet β, stdAddCharVec t = γ := by
  simp [fergusonSothanaphanSpectrum]

private lemma zero_ne_one_zmod {p : ℕ} [Fact p.Prime] : (0 : ZMod p) ≠ 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  exact zero_ne_one

private lemma fsSetBranchOne_inj {p : ℕ} :
    Function.Injective (fun x : ZMod p ↦ (![0, x, 0, x ^ 2] : Fin 4 → ZMod p)) :=
  fun _ _ h ↦ congrFun h 1

private lemma fsSetBranchTwo_inj {p : ℕ} (β : ZMod p) :
    Function.Injective (fun y : ZMod p ↦ (![1, 0, y, β * y ^ 2] : Fin 4 → ZMod p)) :=
  fun _ _ h ↦ congrFun h 2

private lemma fsSet_disjoint {p : ℕ} [Fact p.Prime] (β : ZMod p) :
    Disjoint (fsSetBranchOne (p := p)) (fsSetBranchTwo β) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hz2 with ⟨y, _, hy⟩
  exact zero_ne_one_zmod (congrFun hy 0).symm

private lemma fsFreqBranchOne_inj {p : ℕ} (β : ZMod p) :
    Function.Injective
      (fun u : ZMod p ↦ (![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2, u, u, 0] : Fin 4 → ZMod p)) :=
  fun _ _ h ↦ congrFun h 1

private lemma fsFreqBranchTwo_inj {p : ℕ} (β : ZMod p) :
    Function.Injective
      (fun v : ZMod p ↦ (![(4 : ZMod p)⁻¹ * (β - 1) * v ^ 2, v, β * v, 1] : Fin 4 → ZMod p)) :=
  fun _ _ h ↦ congrFun h 1

private lemma fsFreq_disjoint {p : ℕ} [Fact p.Prime] (β : ZMod p) :
    Disjoint (fsFreqBranchOne β) (fsFreqBranchTwo β) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rcases Finset.mem_image.mp ht1 with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp ht2 with ⟨v, _, hv⟩
  exact zero_ne_one_zmod (congrFun hv 3).symm

/-- Cardinality of `ZMod.fergusonSothanaphanSet` for any prime $p$: $|A| = 2p$. -/
@[simp]
theorem card_fergusonSothanaphanSet {p : ℕ} [Fact p.Prime] (β : ZMod p) :
    (fergusonSothanaphanSet β).card = 2 * p := by
  change (fsSetBranchOne (p := p) ∪ fsSetBranchTwo β).card = 2 * p
  rw [Finset.card_union_of_disjoint (fsSet_disjoint β), fsSetBranchOne, fsSetBranchTwo,
    Finset.card_image_of_injective _ fsSetBranchOne_inj,
    Finset.card_image_of_injective _ (fsSetBranchTwo_inj β),
    Finset.card_univ, ZMod.card]
  omega

/-- Cardinality of `ZMod.fergusonSothanaphanFreqSet` for any prime $p$: $|S| = 2p$. -/
@[simp]
theorem card_fergusonSothanaphanFreqSet {p : ℕ} [Fact p.Prime] (β : ZMod p) :
    (fergusonSothanaphanFreqSet β).card = 2 * p := by
  change (fsFreqBranchOne β ∪ fsFreqBranchTwo β).card = 2 * p
  rw [Finset.card_union_of_disjoint (fsFreq_disjoint β), fsFreqBranchOne, fsFreqBranchTwo,
    Finset.card_image_of_injective _ (fsFreqBranchOne_inj β),
    Finset.card_image_of_injective _ (fsFreqBranchTwo_inj β),
    Finset.card_univ, ZMod.card]
  omega

/-- Cardinality of `ZMod.fergusonSothanaphanSpectrum` for any prime $p$: $|\chi_S| = 2p$. -/
@[simp]
theorem card_fergusonSothanaphanSpectrum {p : ℕ} [Fact p.Prime] (β : ZMod p) :
    (fergusonSothanaphanSpectrum β).card = 2 * p := by
  rw [fergusonSothanaphanSpectrum_def, Finset.card_map, card_fergusonSothanaphanFreqSet]

end Construction

section Spectrality

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hlt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two hlt
  simpa using h2

private lemma sum_stdAddChar_eq_zero {p : ℕ} [Fact p.Prime] :
    ∑ r : ZMod p, stdAddChar r = 0 := by
  have hne : (stdAddChar (N := p)) ≠ 0 := fun h ↦
    zero_ne_one_zmod (injective_stdAddChar
      ((stdAddChar (N := p)).map_zero_eq_one.trans (DFunLike.congr_fun h 1).symm))
  rw [AddChar.sum_eq_ite, ite_eq_right_iff]
  exact fun h ↦ absurd h hne

private lemma sum_stdAddChar_mul_eq_zero {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    ∑ x : ZMod p, stdAddChar (c * x) = 0 := by
  have heq : ∑ x : ZMod p, stdAddChar (c * x) = ∑ y : ZMod p, stdAddChar y :=
    Fintype.sum_equiv (Equiv.mulLeft₀ c hc) (fun x ↦ stdAddChar (c * x)) stdAddChar fun _ ↦ rfl
  rw [heq, sum_stdAddChar_eq_zero]

private lemma card_filter_sq_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {c : ZMod p} (hc : c ≠ 0) :
    (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = c ^ 2).card = 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hfilt : Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = c ^ 2) = {c, -c} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
  rw [hfilt, Finset.card_pair]
  intro hneg
  have h2c : (2 : ZMod p) * c = 0 := calc
    (2 : ZMod p) * c = c - -c := by ring
    _ = 0 := sub_eq_zero.mpr hneg
  exact (mul_eq_zero.mp h2c).elim h2 hc

private lemma sum_stdAddChar_sq_add_nonsquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {β : ZMod p} (hβ : ¬ IsSquare β) :
    ∑ z : ZMod p, stdAddChar (z ^ 2) + ∑ w : ZMod p, stdAddChar (β * w ^ 2) = 0 := by
  have hβ0 : β ≠ 0 := fun h0 ↦ hβ (h0 ▸ IsSquare.zero)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hfib1 : ∑ z : ZMod p, stdAddChar (z ^ 2) =
      ∑ r : ZMod p,
        ((Finset.univ.filter fun z : ZMod p ↦ z ^ 2 = r).card : ℂ) * stdAddChar r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod p)))
      (t := (Finset.univ : Finset (ZMod p))) (g := fun z ↦ z ^ 2) (fun _ _ ↦ Finset.mem_univ _)
      (fun z ↦ stdAddChar (z ^ 2))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc : ∑ z ∈ Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = r), stdAddChar (z ^ 2) =
        ∑ _z ∈ Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = r), stdAddChar r :=
      Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hfib2 : ∑ w : ZMod p, stdAddChar (β * w ^ 2) =
      ∑ r : ZMod p,
        ((Finset.univ.filter fun w : ZMod p ↦ β * w ^ 2 = r).card : ℂ) * stdAddChar r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod p)))
      (t := (Finset.univ : Finset (ZMod p))) (g := fun w ↦ β * w ^ 2)
      (fun _ _ ↦ Finset.mem_univ _) (fun w ↦ stdAddChar (β * w ^ 2))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc : ∑ w ∈ Finset.univ.filter (fun w : ZMod p ↦ β * w ^ 2 = r),
        stdAddChar (β * w ^ 2) =
        ∑ _w ∈ Finset.univ.filter (fun w : ZMod p ↦ β * w ^ 2 = r), stdAddChar r :=
      Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hsum_card : ∀ r : ZMod p,
      (Finset.univ.filter fun z : ZMod p ↦ z ^ 2 = r).card +
        (Finset.univ.filter fun w : ZMod p ↦ β * w ^ 2 = r).card = 2 := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · have hf1 : Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = 0) = {0} := by
        ext z; simp
      have hf2 : Finset.univ.filter (fun w : ZMod p ↦ β * w ^ 2 = 0) = {0} := by
        ext w; simp [mul_eq_zero, hβ0]
      rw [hf1, hf2, Finset.card_singleton]
    · by_cases hr : IsSquare r
      · obtain ⟨a, ha⟩ := hr
        have ha2 : r = a ^ 2 := by rw [ha, sq]
        have ha0 : a ≠ 0 := by
          rintro rfl
          rw [zero_pow (by decide)] at ha2
          exact hr0 ha2
        have hc1 : (Finset.univ.filter fun z : ZMod p ↦ z ^ 2 = r).card = 2 := by
          simp_rw [ha2]; exact card_filter_sq_eq hp ha0
        have hf2 : Finset.univ.filter (fun w : ZMod p ↦ β * w ^ 2 = r) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hweq : β * w ^ 2 = a ^ 2 := (Finset.mem_filter.mp hw).2.trans ha2
          have hw0 : w ≠ 0 := by
            rintro rfl
            rw [zero_pow (by decide), mul_zero] at hweq
            exact ha0 (sq_eq_zero_iff.mp hweq.symm)
          apply hβ
          refine ⟨a * w⁻¹, ?_⟩
          calc β = (β * w ^ 2) * (w ^ 2)⁻¹ := by field_simp [hw0]
            _ = a ^ 2 * (w ^ 2)⁻¹ := by rw [hweq]
            _ = (a * w⁻¹) * (a * w⁻¹) := by ring
        rw [hc1, hf2, Finset.card_empty]
      · have hf1 : Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = r) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          exact hr ⟨z, by rw [← (Finset.mem_filter.mp hz).2, sq]⟩
        have hβpow : β ^ (Fintype.card (ZMod p) / 2) = -1 :=
          (FiniteField.pow_dichotomy hchar hβ0).resolve_left
            (mt (FiniteField.isSquare_iff hchar hβ0).mpr hβ)
        have hrpow : r ^ (Fintype.card (ZMod p) / 2) = -1 :=
          (FiniteField.pow_dichotomy hchar hr0).resolve_left
            (mt (FiniteField.isSquare_iff hchar hr0).mpr hr)
        have hprod_ne : β⁻¹ * r ≠ 0 := mul_ne_zero (inv_ne_zero hβ0) hr0
        have hprod_pow : (β⁻¹ * r) ^ (Fintype.card (ZMod p) / 2) = 1 := by
          rw [mul_pow, inv_pow, hβpow, hrpow]
          norm_num
        obtain ⟨a, ha⟩ := (FiniteField.isSquare_iff hchar hprod_ne).mpr hprod_pow
        have ha2 : r = β * a ^ 2 := by
          have h1 : β⁻¹ * r = a ^ 2 := by rw [ha, sq]
          calc r = β * (β⁻¹ * r) := by rw [mul_inv_cancel_left₀ hβ0]
            _ = β * a ^ 2 := by rw [h1]
        have ha0 : a ≠ 0 := by
          rintro rfl; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero] at ha2; exact hr0 ha2
        have hfilt2 : Finset.univ.filter (fun w : ZMod p ↦ β * w ^ 2 = r) =
            Finset.univ.filter (fun w : ZMod p ↦ w ^ 2 = a ^ 2) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha2]
          exact ⟨fun h ↦ mul_left_cancel₀ hβ0 h, fun h ↦ by rw [h]⟩
        rw [hf1, Finset.card_empty, zero_add, hfilt2, card_filter_sq_eq hp ha0]
  rw [hfib1, hfib2, ← Finset.sum_add_distrib]
  have hcomb : ∑ r : ZMod p,
      (((Finset.univ.filter fun z : ZMod p ↦ z ^ 2 = r).card : ℂ) * stdAddChar r +
        ((Finset.univ.filter fun w : ZMod p ↦ β * w ^ 2 = r).card : ℂ) * stdAddChar r) =
      ∑ r : ZMod p, (2 : ℂ) * stdAddChar r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← add_mul, ← Nat.cast_add, hsum_card r, Nat.cast_ofNat]
  rw [hcomb, ← Finset.mul_sum, sum_stdAddChar_eq_zero, mul_zero]

private lemma sum_fsSet_stdAddCharVec {p : ℕ} [Fact p.Prime] (β : ZMod p)
    (t : Fin 4 → ZMod p) :
    ∑ a ∈ fergusonSothanaphanSet β, stdAddCharVec t a =
      (∑ x : ZMod p, stdAddChar (t 1 * x + t 3 * x ^ 2)) +
        stdAddChar (t 0) * ∑ y : ZMod p, stdAddChar (t 2 * y + t 3 * (β * y ^ 2)) := by
  change ∑ a ∈ fsSetBranchOne (p := p) ∪ fsSetBranchTwo β, stdAddCharVec t a = _
  rw [Finset.sum_union (fsSet_disjoint β)]
  have hs1 : ∑ a ∈ fsSetBranchOne (p := p), stdAddCharVec t a =
      ∑ x : ZMod p, stdAddChar (t 1 * x + t 3 * x ^ 2) := by
    rw [fsSetBranchOne, Finset.sum_image (fun x _ y _ h ↦ fsSetBranchOne_inj h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [stdAddCharVec_apply, dotProduct, Fin.sum_univ_four]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs2 : ∑ a ∈ fsSetBranchTwo β, stdAddCharVec t a =
      stdAddChar (t 0) * ∑ y : ZMod p, stdAddChar (t 2 * y + t 3 * (β * y ^ 2)) := by
    rw [fsSetBranchTwo, Finset.sum_image (fun x _ y _ h ↦ fsSetBranchTwo_inj β h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [stdAddCharVec_apply, dotProduct, Fin.sum_univ_four, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hs1, hs2]

private lemma sum_fsSet_stdAddCharVec_cross {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {β : ZMod p} (hβ : ¬ IsSquare β) (u v : ZMod p) :
    ∑ a ∈ fergusonSothanaphanSet β,
        stdAddCharVec
          (![(4 : ZMod p)⁻¹ * (β - 1) * v ^ 2, v, β * v, 1] -
            ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2, u, u, 0]) a = 0 := by
  have hβ0 : β ≠ 0 := fun h0 ↦ hβ (h0 ▸ IsSquare.zero)
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  let t : Fin 4 → ZMod p :=
    ![(4 : ZMod p)⁻¹ * (β - 1) * v ^ 2, v, β * v, 1] -
      ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2, u, u, 0]
  have ht0 : t 0 = (4 : ZMod p)⁻¹ * (β - 1) * v ^ 2 - (4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2 := by
    simp [t]
  have ht1 : t 1 = v - u := by simp [t]
  have ht2 : t 2 = β * v - u := by simp [t]
  have ht3 : t 3 = 1 := by simp [t]
  rw [sum_fsSet_stdAddCharVec β t, ht0, ht1, ht2, ht3]
  have hsum1 : ∑ x : ZMod p, stdAddChar ((v - u) * x + 1 * x ^ 2) =
      stdAddChar (-((v - u) ^ 2 * (4 : ZMod p)⁻¹)) * ∑ z : ZMod p, stdAddChar (z ^ 2) := by
    have heq : ∑ x : ZMod p, stdAddChar ((v - u) * x + 1 * x ^ 2) =
        ∑ z : ZMod p, stdAddChar (-((v - u) ^ 2 * (4 : ZMod p)⁻¹) + z ^ 2) := by
      refine Fintype.sum_equiv (Equiv.addRight ((v - u) * (2 : ZMod p)⁻¹)) _ _ fun x ↦ ?_
      congr 1
      change (v - u) * x + 1 * x ^ 2 =
        -((v - u) ^ 2 * (4 : ZMod p)⁻¹) + (x + (v - u) * (2 : ZMod p)⁻¹) ^ 2
      have h4eq : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [h4eq]
      field_simp [h2]
      ring
    rw [heq]
    simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
  have hsum2 :
      stdAddChar ((4 : ZMod p)⁻¹ * (β - 1) * v ^ 2 - (4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2) *
          ∑ y : ZMod p, stdAddChar ((β * v - u) * y + 1 * (β * y ^ 2)) =
        stdAddChar (-((v - u) ^ 2 * (4 : ZMod p)⁻¹)) *
          ∑ w : ZMod p, stdAddChar (β * w ^ 2) := by
    have heq : ∑ y : ZMod p, stdAddChar ((β * v - u) * y + 1 * (β * y ^ 2)) =
        ∑ w : ZMod p,
          stdAddChar (-((β * v - u) ^ 2 * (4 * β)⁻¹) + β * w ^ 2) := by
      refine Fintype.sum_equiv (Equiv.addRight ((β * v - u) * (2 * β)⁻¹)) _ _ fun y ↦ ?_
      congr 1
      change (β * v - u) * y + 1 * (β * y ^ 2) =
        -((β * v - u) ^ 2 * (4 * β)⁻¹) + β * (y + (β * v - u) * (2 * β)⁻¹) ^ 2
      have h4eq : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [h4eq]
      field_simp [h2, hβ0]
      ring
    rw [heq]
    simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    have hexp : ((4 : ZMod p)⁻¹ * (β - 1) * v ^ 2 - (4 : ZMod p)⁻¹ * (1 - β⁻¹) * u ^ 2) +
        -((β * v - u) ^ 2 * (4 * β)⁻¹) = -((v - u) ^ 2 * (4 : ZMod p)⁻¹) := by
      field_simp [h4, hβ0]
      ring
    rw [hexp]
  rw [hsum1, hsum2, ← mul_add, sum_stdAddChar_sq_add_nonsquare hp hβ, mul_zero]

/-- For every odd prime $p$ and every non-square $\beta \in \mathbb{Z}/p\mathbb{Z}$,
`ZMod.fergusonSothanaphanSpectrum β` is a character spectrum of
`ZMod.fergusonSothanaphanSet β`. -/
theorem isCharSpectrum_fergusonSothanaphanSet {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {β : ZMod p} (hβ : ¬ IsSquare β) :
    (fergusonSothanaphanSet β).IsCharSpectrum (fergusonSothanaphanSpectrum β) := by
  have hβ0 : β ≠ 0 := fun h0 ↦ hβ (h0 ▸ IsSquare.zero)
  rw [Finset.isCharSpectrum_iff]
  refine ⟨(card_fergusonSothanaphanSpectrum β).trans (card_fergusonSothanaphanSet β).symm, ?_⟩
  intro γ₁ hγ₁ γ₂ hγ₂ hne
  rcases (mem_fergusonSothanaphanSpectrum_iff β γ₁).mp hγ₁ with ⟨s₁, hs₁, rfl⟩
  rcases (mem_fergusonSothanaphanSpectrum_iff β γ₂).mp hγ₂ with ⟨s₂, hs₂, rfl⟩
  have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg stdAddCharVec h)
  have hconj : ∀ (t₁ t₂ : Fin 4 → ZMod p),
      ∑ a ∈ fergusonSothanaphanSet β, stdAddCharVec t₁ a * star (stdAddCharVec t₂ a) =
        ∑ a ∈ fergusonSothanaphanSet β, stdAddCharVec (t₁ - t₂) a := by
    intro t₁ t₂
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sub_eq_add_neg, stdAddCharVec_add, stdAddCharVec_neg, AddChar.add_apply,
      AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]
  rcases (mem_fergusonSothanaphanFreqSet_iff β s₁).mp hs₁ with ⟨u₁, rfl⟩ | ⟨v₁, rfl⟩ <;>
    rcases (mem_fergusonSothanaphanFreqSet_iff β s₂).mp hs₂ with ⟨u₂, rfl⟩ | ⟨v₂, rfl⟩
  · have hune : u₁ - u₂ ≠ 0 := by
      intro h0
      apply hsne
      have hu : u₁ = u₂ := sub_eq_zero.mp h0
      subst hu
      rfl
    rw [hconj, sum_fsSet_stdAddCharVec]
    have ht1 : (![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u₁ ^ 2, u₁, u₁, 0] -
        ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u₂ ^ 2, u₂, u₂, 0]) 1 = u₁ - u₂ := by simp
    have ht2 : (![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u₁ ^ 2, u₁, u₁, 0] -
        ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u₂ ^ 2, u₂, u₂, 0]) 2 = u₁ - u₂ := by simp
    have ht3 : (![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u₁ ^ 2, u₁, u₁, 0] -
        ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u₂ ^ 2, u₂, u₂, 0]) 3 = 0 := by simp
    rw [ht1, ht2, ht3]
    simp only [zero_mul, add_zero]
    rw [sum_stdAddChar_mul_eq_zero hune, mul_zero, add_zero]
  · rw [← star_eq_zero, star_sum]
    have hflip : ∑ a ∈ fergusonSothanaphanSet β,
        star (stdAddCharVec ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u₁ ^ 2, u₁, u₁, 0] a *
          star (stdAddCharVec ![(4 : ZMod p)⁻¹ * (β - 1) * v₂ ^ 2, v₂, β * v₂, 1] a)) =
        ∑ a ∈ fergusonSothanaphanSet β,
          stdAddCharVec ![(4 : ZMod p)⁻¹ * (β - 1) * v₂ ^ 2, v₂, β * v₂, 1] a *
            star (stdAddCharVec ![(4 : ZMod p)⁻¹ * (1 - β⁻¹) * u₁ ^ 2, u₁, u₁, 0] a) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [star_mul, star_star]
    rw [hflip, hconj, sum_fsSet_stdAddCharVec_cross hp hβ u₁ v₂]
  · rw [hconj, sum_fsSet_stdAddCharVec_cross hp hβ u₂ v₁]
  · have hvne : v₁ - v₂ ≠ 0 := by
      intro h0
      apply hsne
      have hv : v₁ = v₂ := sub_eq_zero.mp h0
      subst hv
      rfl
    have hβvne : β * (v₁ - v₂) ≠ 0 := mul_ne_zero hβ0 hvne
    rw [hconj, sum_fsSet_stdAddCharVec]
    have ht1 : (![(4 : ZMod p)⁻¹ * (β - 1) * v₁ ^ 2, v₁, β * v₁, 1] -
        ![(4 : ZMod p)⁻¹ * (β - 1) * v₂ ^ 2, v₂, β * v₂, 1]) 1 = v₁ - v₂ := by simp
    have ht2 : (![(4 : ZMod p)⁻¹ * (β - 1) * v₁ ^ 2, v₁, β * v₁, 1] -
        ![(4 : ZMod p)⁻¹ * (β - 1) * v₂ ^ 2, v₂, β * v₂, 1]) 2 = β * (v₁ - v₂) := by
      simp [mul_sub]
    have ht3 : (![(4 : ZMod p)⁻¹ * (β - 1) * v₁ ^ 2, v₁, β * v₁, 1] -
        ![(4 : ZMod p)⁻¹ * (β - 1) * v₂ ^ 2, v₂, β * v₂, 1]) 3 = 0 := by simp
    rw [ht1, ht2, ht3]
    simp only [zero_mul, add_zero]
    rw [sum_stdAddChar_mul_eq_zero hvne, sum_stdAddChar_mul_eq_zero hβvne, mul_zero, add_zero]

/-- For every odd prime $p$ and every non-square $\beta \in \mathbb{Z}/p\mathbb{Z}$,
`ZMod.fergusonSothanaphanSet β` is spectral in $(\mathbb{Z}/p\mathbb{Z})^4$. -/
theorem isSpectral_fergusonSothanaphanSet {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {β : ZMod p} (hβ : ¬ IsSquare β) :
    (fergusonSothanaphanSet β).IsSpectral := by
  rw [Finset.isSpectral_iff]
  exact ⟨fergusonSothanaphanSpectrum β, isCharSpectrum_fergusonSothanaphanSet hp hβ⟩

/-- For every odd prime $p$ and every non-square $\beta \in \mathbb{Z}/p\mathbb{Z}$,
`ZMod.fergusonSothanaphanSet β` weakly pd-tiles $(\mathbb{Z}/p\mathbb{Z})^4$. -/
theorem isWeakPdTile_fergusonSothanaphanSet {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {β : ZMod p} (hβ : ¬ IsSquare β) :
    (fergusonSothanaphanSet β).IsWeakPdTile := by
  have hne : (fergusonSothanaphanSet β).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have hcard := card_fergusonSothanaphanSet β
    rw [h0, Finset.card_empty] at hcard
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    omega
  exact (isSpectral_fergusonSothanaphanSet hp hβ).isWeakPdTile hne

/-- For every odd prime $p$ and any $\beta \in \mathbb{Z}/p\mathbb{Z}$,
`ZMod.fergusonSothanaphanSet β` does not tile $(\mathbb{Z}/p\mathbb{Z})^4$ properly,
because $2p \nmid p^4$. -/
theorem not_isAddTile_fergusonSothanaphanSet {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (β : ZMod p) :
    ¬ (fergusonSothanaphanSet β).IsAddTile := by
  intro htile
  have hdvd : (fergusonSothanaphanSet β).card ∣ Fintype.card (Fin 4 → ZMod p) := htile.card_dvd
  rw [card_fergusonSothanaphanSet, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hdvd
  have h2dvd : 2 ∣ p ^ 3 := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hpow : p ^ 4 = p * p ^ 3 := by ring
    rw [hpow, mul_assoc, mul_left_comm] at hk
    exact mul_left_cancel₀ hp0 hk
  have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  have hpeq : 2 = p := ((Fact.out : p.Prime).eq_one_or_self_of_dvd 2 h2p).resolve_left (by decide)
  exact hp hpeq.symm

end Spectrality

section Witnesses

/-- Concrete non-square witness in $\mathbb{Z}/3\mathbb{Z}$: $2$ is not a square mod $3$. -/
theorem not_isSquare_two_zmodThree : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

/-- Concrete Ferguson--Sothanaphan witness in $(\mathbb{Z}/3\mathbb{Z})^4$ with $\beta = 2$:
$A$ and $S$ each have cardinality $6$, $S$ is a character spectrum of $A$, $A$ is spectral and
weakly pd-tiles $(\mathbb{Z}/3\mathbb{Z})^4$, yet $A$ does not tile
$(\mathbb{Z}/3\mathbb{Z})^4$. -/
theorem fergusonSothanaphanSet_zmodThree_witness :
    (fergusonSothanaphanSet (2 : ZMod 3)).card = 6 ∧
      (fergusonSothanaphanSpectrum (2 : ZMod 3)).card = 6 ∧
      (fergusonSothanaphanSet (2 : ZMod 3)).IsCharSpectrum
        (fergusonSothanaphanSpectrum (2 : ZMod 3)) ∧
      (fergusonSothanaphanSet (2 : ZMod 3)).IsSpectral ∧
      (fergusonSothanaphanSet (2 : ZMod 3)).IsWeakPdTile ∧
      ¬ (fergusonSothanaphanSet (2 : ZMod 3)).IsAddTile := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp3 : (3 : ℕ) ≠ 2 := by decide
  exact ⟨card_fergusonSothanaphanSet (2 : ZMod 3),
    card_fergusonSothanaphanSpectrum (2 : ZMod 3),
    isCharSpectrum_fergusonSothanaphanSet hp3 not_isSquare_two_zmodThree,
    isSpectral_fergusonSothanaphanSet hp3 not_isSquare_two_zmodThree,
    isWeakPdTile_fergusonSothanaphanSet hp3 not_isSquare_two_zmodThree,
    not_isAddTile_fergusonSothanaphanSet hp3 (2 : ZMod 3)⟩

private lemma zmodThree_sq_ne_two : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by
  decide

private lemma zmodThree_one_mul_sq_ne_two : ∀ y : ZMod 3, 1 * y ^ 2 ≠ 2 := by
  decide

private lemma zmodThree_one_ne_zero : (1 : ZMod 3) ≠ 0 := by
  decide

private lemma zmodThree_freq_diff :
    (![(4 : ZMod 3)⁻¹ * ((1 : ZMod 3) - 1) * 0 ^ 2, 0, 1 * 0, 1] : Fin 4 → ZMod 3) -
      ![(4 : ZMod 3)⁻¹ * (1 - (1 : ZMod 3)⁻¹) * 0 ^ 2, 0, 0, 0] = ![0, 0, 0, 1] := by
  decide

/-- Negative sharpness witness in $(\mathbb{Z}/3\mathbb{Z})^4$: when $\beta = 1$ (a square in
$\mathbb{Z}/3\mathbb{Z}$), `ZMod.fergusonSothanaphanSpectrum 1` fails to be a character spectrum
of `ZMod.fergusonSothanaphanSet 1`, showing that the non-square hypothesis on $\beta$ is
essential. -/
theorem not_isCharSpectrum_fergusonSothanaphanSet_zmodThree_one :
    ¬ (fergusonSothanaphanSet (1 : ZMod 3)).IsCharSpectrum
        (fergusonSothanaphanSpectrum (1 : ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hspec
  let s₁ : Fin 4 → ZMod 3 := ![(4 : ZMod 3)⁻¹ * ((1 : ZMod 3) - 1) * 0 ^ 2, 0, 1 * 0, 1]
  let s₂ : Fin 4 → ZMod 3 := ![(4 : ZMod 3)⁻¹ * (1 - (1 : ZMod 3)⁻¹) * 0 ^ 2, 0, 0, 0]
  have hs₁ : s₁ ∈ fergusonSothanaphanFreqSet (1 : ZMod 3) :=
    (mem_fergusonSothanaphanFreqSet_iff (1 : ZMod 3) s₁).mpr (Or.inr ⟨0, rfl⟩)
  have hs₂ : s₂ ∈ fergusonSothanaphanFreqSet (1 : ZMod 3) :=
    (mem_fergusonSothanaphanFreqSet_iff (1 : ZMod 3) s₂).mpr (Or.inl ⟨0, rfl⟩)
  have hγ₁ : stdAddCharVec s₁ ∈ fergusonSothanaphanSpectrum (1 : ZMod 3) :=
    (mem_fergusonSothanaphanSpectrum_iff (1 : ZMod 3) _).mpr ⟨s₁, hs₁, rfl⟩
  have hγ₂ : stdAddCharVec s₂ ∈ fergusonSothanaphanSpectrum (1 : ZMod 3) :=
    (mem_fergusonSothanaphanSpectrum_iff (1 : ZMod 3) _).mpr ⟨s₂, hs₂, rfl⟩
  have hne : stdAddCharVec s₁ ≠ stdAddCharVec s₂ := by
    intro h
    have heq := stdAddCharVec_injective h
    have h3 : s₁ 3 = s₂ 3 := congrFun heq 3
    exact zmodThree_one_ne_zero h3
  have hdft0 := hspec.realDft_indicator_sub_eq_zero hγ₁ hγ₂ hne
  have hsub : stdAddCharVec s₁ - stdAddCharVec s₂ = stdAddCharVec ![0, 0, 0, 1] := by
    rw [sub_eq_add_neg, ← stdAddCharVec_neg, ← stdAddCharVec_add, ← sub_eq_add_neg]
    exact congrArg stdAddCharVec zmodThree_freq_diff
  rw [hsub] at hdft0
  have hfilt := (AddChar.realDft_indicator_eq_zero_iff_card_filter_eq
    (fun x : Fin 4 → ZMod 3 ↦ by
      ext i; rw [Pi.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, Pi.zero_apply])
    (fergusonSothanaphanSet (1 : ZMod 3)) (stdAddCharVec ![0, 0, 0, 1])).mp hdft0 2
  have hempty : @Finset.filter (Fin 4 → ZMod 3)
      (fun a ↦ stdAddCharVec (![(0 : ZMod 3), 0, 0, 1] : Fin 4 → ZMod 3) a =
        stdAddChar (2 : ZMod 3))
      (Classical.decPred _) (fergusonSothanaphanSet (1 : ZMod 3)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haA, heq⟩
    have hdot : dotProduct (![(0 : ZMod 3), 0, 0, 1] : Fin 4 → ZMod 3) a = a 3 := by
      rw [dotProduct, Fin.sum_univ_four]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have ha3 : a 3 = 2 := by
      rw [stdAddCharVec_apply, hdot] at heq
      exact injective_stdAddChar heq
    rcases (mem_fergusonSothanaphanSet_iff (1 : ZMod 3) a).mp haA with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact zmodThree_sq_ne_two x (by simpa using ha3)
    · exact zmodThree_one_mul_sq_ne_two y (by simpa using ha3)
  rw [hempty, Finset.card_empty, zero_mul, card_fergusonSothanaphanSet] at hfilt
  omega

end Witnesses

end ZMod

namespace AddCommGroup

section NonPdFlat

/-- For every odd prime $p$, the group $(\mathbb{Z}/p\mathbb{Z})^4$ (`Fin 4 → ZMod p`) is not
pd-flat. -/
theorem not_isPdFlat_zmod_four {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ¬ IsPdFlat (Fin 4 → ZMod p) := by
  intro hflat
  obtain ⟨β, hβ⟩ := ZMod.exists_nonsquare_zmod hp
  exact ZMod.not_isAddTile_fergusonSothanaphanSet hp β
    ((isPdFlat_iff _).mp hflat (ZMod.fergusonSothanaphanSet β)
      (ZMod.isWeakPdTile_fergusonSothanaphanSet hp hβ))

private def finSplitEquiv {d : ℕ} (hd : 4 ≤ d) : Fin 4 ⊕ Fin (d - 4) ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))

private def zmodPowSplitAddEquiv (p d : ℕ) (hd : 4 ≤ d) :
    (Fin d → ZMod p) ≃+ (Fin 4 → ZMod p) × (Fin (d - 4) → ZMod p) where
  toFun v := (fun i ↦ v (finSplitEquiv hd (Sum.inl i)),
    fun j ↦ v (finSplitEquiv hd (Sum.inr j)))
  invFun w k := Sum.elim w.1 w.2 ((finSplitEquiv hd).symm k)
  left_inv v := by
    ext k
    dsimp only
    rcases hk : (finSplitEquiv hd).symm k with i | j
    · have hkf : finSplitEquiv hd (Sum.inl i) = k := by
        rw [← hk, Equiv.apply_symm_apply]
      rw [Sum.elim_inl, hkf]
    · have hkf : finSplitEquiv hd (Sum.inr j) = k := by
        rw [← hk, Equiv.apply_symm_apply]
      rw [Sum.elim_inr, hkf]
  right_inv w := by
    ext i <;> simp
  map_add' _ _ := by
    ext i <;> rfl

/-- For every odd prime $p$ and every integer $d \ge 4$, the group $(\mathbb{Z}/p\mathbb{Z})^d$
(`Fin d → ZMod p`) is not pd-flat. -/
theorem not_isPdFlat_zmod_pow {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hd : 4 ≤ d) :
    ¬ IsPdFlat (Fin d → ZMod p) := by
  intro hflat
  exact not_isPdFlat_zmod_four hp
    (isPdFlat_left_of_prod (isPdFlat_of_addEquiv (zmodPowSplitAddEquiv p d hd) hflat))

end NonPdFlat

end AddCommGroup
