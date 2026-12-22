module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Multidimensional Kruskal–Katona Theorem

Defines `Finset.prodShadow` (the product shadow of a finite family of `d`-tuples of finite sets)
and proves Lovász's (1979) real-valued 1-dimensional Kruskal–Katona theorem via Frankl's (1984)
compression argument, together with Bukh's multidimensional Kruskal–Katona theorem and its
iterated form.

## Main declarations

- `Finset.prodShadow`, `Finset.prodShadow_def`, `Finset.mem_prodShadow`,
  `Finset.mem_prodShadow_iff_exists_erase`, `Finset.prodShadow_empty`, `Finset.prodShadow_mono`,
  `Finset.prodShadow_monotone`, `Finset.sized_prodShadow`, `Finset.prodShadow_zero`,
  `Finset.prodShadow_eq_empty_of_zero`, `Finset.mem_prodShadow_iterate`,
  `Finset.sized_prodShadow_iterate`: product shadow and basic API.
- `Finset.kruskal_katona_real`: Lovász's real-valued 1D Kruskal–Katona lower bound.
- `Finset.multidimensional_kruskal_katona`, `Finset.multidimensional_kruskal_katona_eq`,
  `Finset.multidimensional_kruskal_katona_iterate`: Bukh's multidimensional theorem.

## References

- J. B. Kruskal (1963), *The number of simplices in a complex*, Math. Optim. Tech., 251–278.
- G. O. H. Katona (1968), *A theorem of finite sets*, Theory of Graphs (Tihany, 1966), 187–207.
- L. Lovász (1979), *Combinatorial Problems and Exercises*, North-Holland, Problem 13.31.
- P. Frankl (1984), *A new short proof for the Kruskal–Katona theorem*, Discrete Math. 48,
  327–329.
- B. Bukh, *Multidimensional Kruskal–Katona theorem*.
* Boris Bukh, *Radon partitions in convexity spaces*, arXiv:1009.2384 (2010) (source licensed
  under CC-PDDC).
-/

public section

open scoped FinsetFamily

namespace Finset

section ProductShadow

/-- The product shadow of a finite family `ℱ` of `d`-tuples of finite sets is the family of
tuples `T` obtained by deleting one element from each coordinate `S i` of some tuple `S ∈ ℱ`. -/
def prodShadow {α : Type*} [DecidableEq α] {d : ℕ}
    (ℱ : Finset (Fin d → Finset α)) : Finset (Fin d → Finset α) :=
  ℱ.biUnion fun S ↦ Fintype.piFinset fun i ↦ ∂ {S i}

/-- Unfolding lemma for `Finset.prodShadow`. -/
theorem prodShadow_def {α : Type*} [DecidableEq α] {d : ℕ}
    (ℱ : Finset (Fin d → Finset α)) :
    prodShadow ℱ = ℱ.biUnion fun S ↦ Fintype.piFinset fun i ↦ ∂ {S i} := by
  rw [prodShadow]

/-- Membership characterization for `Finset.prodShadow`: `T ∈ prodShadow ℱ` iff there exists
`S ∈ ℱ` such that `T i ∈ ∂ {S i}` for every coordinate `i`. -/
theorem mem_prodShadow {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ : Finset (Fin d → Finset α)} {T : Fin d → Finset α} :
    T ∈ prodShadow ℱ ↔ ∃ S ∈ ℱ, ∀ i, T i ∈ ∂ {S i} := by
  simp [prodShadow]

/-- Elementwise deletion characterization for `Finset.prodShadow`. -/
theorem mem_prodShadow_iff_exists_erase {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ : Finset (Fin d → Finset α)} {T : Fin d → Finset α} :
    T ∈ prodShadow ℱ ↔
      ∃ S ∈ ℱ, ∃ x : Fin d → α, (∀ i, x i ∈ S i) ∧ ∀ i, T i = (S i).erase (x i) := by
  rw [mem_prodShadow]
  constructor
  · rintro ⟨S, hS, hT⟩
    have hcoord : ∀ i : Fin d, ∃ a ∈ S i, (S i).erase a = T i := fun i ↦ by
      simpa [mem_shadow_iff, mem_singleton] using hT i
    choose x hxmem hxer using hcoord
    exact ⟨S, hS, x, hxmem, fun i ↦ (hxer i).symm⟩
  · rintro ⟨S, hS, x, hxmem, hTer⟩
    exact ⟨S, hS, fun i ↦ hTer i ▸ erase_mem_shadow (mem_singleton_self (S i)) (hxmem i)⟩

/-- The product shadow of the empty family is empty. -/
@[simp]
theorem prodShadow_empty {α : Type*} [DecidableEq α] {d : ℕ} :
    prodShadow (∅ : Finset (Fin d → Finset α)) = ∅ := by ext T; simp [mem_prodShadow]

/-- Monotonicity of `Finset.prodShadow` under subset inclusion. -/
theorem prodShadow_mono {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ 𝒢 : Finset (Fin d → Finset α)} (hℱ𝒢 : ℱ ⊆ 𝒢) :
    prodShadow ℱ ⊆ prodShadow 𝒢 := fun _ hT ↦
  let ⟨S, hS, hTS⟩ := mem_prodShadow.mp hT
  mem_prodShadow.mpr ⟨S, hℱ𝒢 hS, hTS⟩

/-- Monotonicity of `Finset.prodShadow` as a `Monotone` function. -/
theorem prodShadow_monotone {α : Type*} [DecidableEq α] {d : ℕ} :
    Monotone (prodShadow (α := α) (d := d)) := fun _ _ h ↦ prodShadow_mono h

/-- If every coordinate of every tuple in `ℱ` has size `r`, then every coordinate of every tuple
in `prodShadow ℱ` has size `r - 1`. -/
theorem sized_prodShadow {α : Type*} [DecidableEq α] {d r : ℕ}
    {ℱ : Finset (Fin d → Finset α)} (hℱ : ∀ S ∈ ℱ, ∀ i, #(S i) = r) :
    ∀ T ∈ prodShadow ℱ, ∀ i, #(T i) = r - 1 := fun T hT i ↦ by
  obtain ⟨S, hS, hTS⟩ := mem_prodShadow.mp hT
  exact Set.Sized.shadow (fun _ hA ↦ by
    rw [mem_coe, mem_singleton] at hA; exact hA ▸ hℱ S hS i) (hTS i)

/-- In dimension `d = 0`, the product shadow fixes every family. -/
theorem prodShadow_zero {α : Type*} [DecidableEq α] (ℱ : Finset (Fin 0 → Finset α)) :
    prodShadow ℱ = ℱ := by
  ext T; rw [mem_prodShadow]
  exact ⟨fun ⟨S, hS, _⟩ ↦ Subsingleton.elim T S ▸ hS, fun hT ↦ ⟨T, hT, fun i ↦ Fin.elim0 i⟩⟩

/-- In positive dimension `d ≥ 1`, if every tuple in `ℱ` has coordinate size `0`, then its
product shadow is empty. -/
theorem prodShadow_eq_empty_of_zero {α : Type*} [DecidableEq α] {d : ℕ} (hd : 1 ≤ d)
    {ℱ : Finset (Fin d → Finset α)} (hℱ : ∀ S ∈ ℱ, ∀ i, #(S i) = 0) :
    prodShadow ℱ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro T hT
  obtain ⟨S, hS, x, hxmem, -⟩ := mem_prodShadow_iff_exists_erase.mp hT
  have hzero := hℱ S hS ⟨0, hd⟩
  rw [card_eq_zero] at hzero
  exact notMem_empty (x ⟨0, hd⟩) (hzero ▸ hxmem ⟨0, hd⟩)

/-- Membership characterization for iterated product shadows. -/
theorem mem_prodShadow_iterate {α : Type*} [DecidableEq α] {d j : ℕ}
    {ℱ : Finset (Fin d → Finset α)} {T : Fin d → Finset α} :
    T ∈ prodShadow^[j] ℱ ↔ ∃ S ∈ ℱ, ∀ i, T i ∈ ∂^[j] {S i} := by
  induction j generalizing T with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mem_singleton]
    exact ⟨fun hT ↦ ⟨T, hT, fun _ ↦ rfl⟩, fun ⟨S, hS, hTS⟩ ↦ (funext hTS).symm ▸ hS⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', mem_prodShadow]; constructor
    · rintro ⟨U, hU, hTU⟩; obtain ⟨S, hS, hUS⟩ := ih.mp hU
      exact ⟨S, hS, fun i ↦ (Function.iterate_succ_apply' (∂ ·) j {S i}).symm ▸
        shadow_mono (singleton_subset_iff.mpr (hUS i)) (hTU i)⟩
    · rintro ⟨S, hS, hTS⟩
      have hcoord : ∀ i : Fin d, ∃ A ∈ ∂^[j] {S i}, T i ∈ ∂ {A} := fun i ↦ by
        obtain ⟨A, hA, a, ha, heq⟩ := mem_shadow_iff.mp
          (by simpa [Function.iterate_succ_apply'] using hTS i)
        exact ⟨A, hA, heq ▸ erase_mem_shadow (mem_singleton_self A) ha⟩
      choose U hUS hTU using hcoord; exact ⟨U, ih.mpr ⟨S, hS, hUS⟩, hTU⟩

/-- Iterated product shadows reduce coordinate sizes from `r` to `r - j`. -/
theorem sized_prodShadow_iterate {α : Type*} [DecidableEq α] {d r j : ℕ}
    {ℱ : Finset (Fin d → Finset α)} (hℱ : ∀ S ∈ ℱ, ∀ i, #(S i) = r) :
    ∀ T ∈ prodShadow^[j] ℱ, ∀ i, #(T i) = r - j := fun T hT i ↦ by
  obtain ⟨S, hS, hTS⟩ := mem_prodShadow_iterate.mp hT
  exact Set.Sized.shadow_iterate (fun _ hA ↦ by
    rw [mem_coe, mem_singleton] at hA; exact hA ▸ hℱ S hS i) (hTS i)

end ProductShadow

section RealBinomialAndOneD

private lemma chooseReal_eq_prod (t : ℝ) (r : ℕ) :
    Ring.choose t r = (∏ i ∈ range r, (t - i)) / r.factorial := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose t r
  rw [show (descPochhammer ℤ r).smeval t = ∏ i ∈ range r, (t - i) by
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, algebraMap_int_eq,
      ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range],
    nsmul_eq_mul] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero), mul_comm, h]

private lemma chooseReal_succ (t : ℝ) (r : ℕ) :
    (r + 1 : ℝ) * Ring.choose t (r + 1) = (t - r) * Ring.choose t r := by
  rw [chooseReal_eq_prod, chooseReal_eq_prod, prod_range_succ, Nat.factorial_succ]
  push_cast
  have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hr1 : (r + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero r; field_simp

private lemma chooseReal_pascal (t : ℝ) (r : ℕ) :
    Ring.choose t (r + 1) = Ring.choose (t - 1) r + Ring.choose (t - 1) (r + 1) := by
  have hp := Ring.choose_succ_succ (t - 1) r; rwa [sub_add_cancel] at hp

private lemma chooseReal_nonneg {t : ℝ} {r : ℕ} (ht : ((r - 1 : ℕ) : ℝ) ≤ t) :
    0 ≤ Ring.choose t r :=
  chooseReal_eq_prod t r ▸ div_nonneg (prod_nonneg fun _ hi ↦ sub_nonneg.mpr
    ((Nat.cast_le.mpr (Nat.le_sub_one_of_lt (mem_range.mp hi))).trans ht)) (Nat.cast_nonneg _)

private lemma chooseReal_pos {t : ℝ} {r : ℕ} (_hr : 1 ≤ r) (ht : ((r - 1 : ℕ) : ℝ) < t) :
    0 < Ring.choose t r :=
  chooseReal_eq_prod t r ▸ div_pos (prod_pos fun _ hi ↦ sub_pos.mpr
    ((Nat.cast_le.mpr (Nat.le_sub_one_of_lt (mem_range.mp hi))).trans_lt ht))
    (Nat.cast_pos.mpr r.factorial_pos)

private lemma chooseReal_strictMonoOn {r : ℕ} (hr : 1 ≤ r) :
    StrictMonoOn (fun t : ℝ ↦ Ring.choose t r) (Set.Ici ((r - 1 : ℕ) : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction k with
  | zero => intro a _ b _ hab; simpa [Ring.choose_one_right] using hab
  | succ k ih =>
    intro a ha b hb hab; dsimp only; rw [Set.mem_Ici, Nat.add_sub_cancel] at ha hb
    have ha' : ((k + 1 - 1 : ℕ) : ℝ) ≤ a := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ha
    have hb' : ((k + 1 - 1 : ℕ) : ℝ) < b := lt_of_le_of_lt ha' hab
    rw [← mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) + 1 : ℝ)),
      chooseReal_succ a (k + 1), chooseReal_succ b (k + 1)]
    exact (mul_le_mul_of_nonneg_left (ih (Set.mem_Ici.mpr ha')
      (Set.mem_Ici.mpr hb'.le) hab).le (sub_nonneg.mpr ha)).trans_lt
      (mul_lt_mul_of_pos_right (sub_lt_sub_right hab _)
        (chooseReal_pos (Nat.le_add_left 1 k) hb'))

private lemma chooseReal_continuous (r : ℕ) : Continuous (fun t : ℝ ↦ Ring.choose t r) := by
  simp_rw [chooseReal_eq_prod]; fun_prop

private lemma chooseReal_self (r : ℕ) : Ring.choose (r : ℝ) r = 1 := by
  rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

private lemma chooseReal_surjOn {r : ℕ} (hr : 1 ≤ r) :
    Set.SurjOn (fun t : ℝ ↦ Ring.choose t r) (Set.Ici (r : ℝ)) (Set.Ici 1) := by
  intro y hy; rw [Set.mem_Ici] at hy; let B : ℝ := (r : ℝ) + r.factorial * y
  have hB_ge : y ≤ Ring.choose B r := by
    rw [chooseReal_eq_prod, le_div_iff₀ (Nat.cast_pos.mpr r.factorial_pos), mul_comm]
    have h1 : 1 ≤ (r.factorial : ℝ) * y :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast r.factorial_pos) hy
    calc (r.factorial : ℝ) * y ≤ ((r.factorial : ℝ) * y) ^ r := le_self_pow₀ h1 (by omega)
      _ = ∏ _ ∈ range r, ((r.factorial : ℝ) * y) := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range r, (B - i) := prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by
          have : (i : ℝ) ≤ r := Nat.cast_le.mpr (mem_range.mp hi).le; dsimp [B]; linarith
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (le_add_of_nonneg_right (by positivity) :
    (r : ℝ) ≤ B) (chooseReal_continuous r).continuousOn ⟨(chooseReal_self r) ▸ hy, hB_ge⟩
  exact ⟨t, ht.1, hty⟩

private lemma chooseReal_pred_le_self {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) ≤ x) :
    Ring.choose (x - 1) (r - 1) ≤ Ring.choose x r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hfac : ((m + 1 : ℕ) : ℝ) * Ring.choose x (m + 1) = x * Ring.choose (x - 1) m := by
    rw [chooseReal_eq_prod, chooseReal_eq_prod, Nat.factorial_succ, Nat.cast_mul,
      prod_range_succ', show ∏ i ∈ range m, (x - ↑(i + 1)) = ∏ i ∈ range m, (x - 1 - ↑i) from
        prod_congr rfl fun _ _ ↦ by push_cast; ring]
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_zero, sub_zero]; field_simp
  have hnn : 0 ≤ Ring.choose (x - 1) m := chooseReal_nonneg
    ((Nat.cast_le.mpr (Nat.sub_le m 1)).trans (by push_cast at hx ⊢; linarith))
  rw [Nat.add_sub_cancel]; have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hr
  nlinarith

private def colexSpace (n r : ℕ) : Finset (Colex (Finset (Fin n))) :=
  (powersetCard r (univ : Finset (Fin n))).image toColex

private lemma mem_colexSpace_iff {n r : ℕ} {A : Finset (Fin n)} :
    toColex A ∈ colexSpace n r ↔ #A = r := by simp [colexSpace, mem_powersetCard]

private def colexIso (n r : ℕ) : Fin #(colexSpace n r) ≃o ↥(colexSpace n r) :=
  (colexSpace n r).orderIsoOfFin rfl

private def setAt (n r : ℕ) (z : Fin #(colexSpace n r)) : Finset (Fin n) :=
  ofColex ((colexIso n r) z).val

private lemma setAt_card {n r : ℕ} (z : Fin #(colexSpace n r)) : #(setAt n r z) = r := by
  obtain ⟨B, hB, hBz⟩ := mem_image.mp ((colexIso n r) z).property
  rw [setAt, ← hBz, ofColex_toColex]; exact (mem_powersetCard.mp hB).2

private lemma setAt_injective (n r : ℕ) : Function.Injective (setAt n r) :=
  fun _ _ h ↦ (colexIso n r).injective (Subtype.ext (ofColex.injective h))

private def idxOf (n r : ℕ) {A : Finset (Fin n)} (hA : #A = r) : Fin #(colexSpace n r) :=
  (colexIso n r).symm ⟨toColex A, mem_colexSpace_iff.mpr hA⟩

private lemma idxOf_setAt {n r : ℕ} (z : Fin #(colexSpace n r)) : idxOf n r (setAt_card z) = z :=
  (colexIso n r).injective (Subtype.ext (by simp [idxOf, setAt]))

private lemma setAt_idxOf {n r : ℕ} {A : Finset (Fin n)} (hA : #A = r) :
    setAt n r (idxOf n r hA) = A := by simp [setAt, idxOf]

private lemma idxOf_lt_iff {n r : ℕ} {A B : Finset (Fin n)} (hA : #A = r) (hB : #B = r) :
    idxOf n r hA < idxOf n r hB ↔ toColex A < toColex B := by
  rw [← (colexIso n r).lt_iff_lt, Subtype.mk_lt_mk]; simp [idxOf]

private def initSegFin (n r y : ℕ) : Finset (Finset (Fin n)) :=
  (univ.filter fun z : Fin #(colexSpace n r) ↦ (z : ℕ) < y).image (setAt n r)

private lemma mem_initSegFin_iff {n r y : ℕ} {A : Finset (Fin n)} :
    A ∈ initSegFin n r y ↔ ∃ hA : #A = r, (idxOf n r hA : ℕ) < y := by
  rw [initSegFin, mem_image]
  exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ ⟨setAt_card z, by rw [idxOf_setAt]; exact (mem_filter.mp hz).2⟩,
    fun ⟨hA, hy⟩ ↦ ⟨idxOf n r hA, mem_filter.mpr ⟨mem_univ _, hy⟩, setAt_idxOf hA⟩⟩

private lemma initSegFin_isInitSeg (n r y : ℕ) : Colex.IsInitSeg (initSegFin n r y) r := by
  refine ⟨fun A hA ↦ (mem_initSegFin_iff.mp (mem_coe.mp hA)).1, fun S T hS ⟨hTS, hTr⟩ ↦ ?_⟩
  obtain ⟨hSr, hSy⟩ := mem_initSegFin_iff.mp hS
  exact mem_initSegFin_iff.mpr ⟨hTr, (Fin.lt_def.mp ((idxOf_lt_iff hTr hSr).mpr hTS)).trans hSy⟩

private lemma card_initSegFin {n r y : ℕ} (hy : y ≤ #(colexSpace n r)) :
    #(initSegFin n r y) = y := by
  rw [initSegFin, card_image_of_injective _ (setAt_injective n r)]
  exact (card_nbij (t := range y) (fun z : Fin #(colexSpace n r) ↦ (z : ℕ))
    (fun _ hz ↦ mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hz)).2))
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ let hm' := mem_range.mp (mem_coe.mp hm)
      ⟨⟨m, hm'.trans_le hy⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hm'⟩), rfl⟩).trans
    (card_range y)

private lemma initSegFin_mono {n r y₁ y₂ : ℕ} (h : y₁ ≤ y₂) :
    initSegFin n r y₁ ⊆ initSegFin n r y₂ := fun _ hA ↦
  let ⟨hAr, hlt⟩ := mem_initSegFin_iff.mp hA; mem_initSegFin_iff.mpr ⟨hAr, hlt.trans_le h⟩

private lemma card_le_colexSpace {n r : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r) : #𝒜 ≤ #(colexSpace n r) := by
  rw [← card_image_of_injective 𝒜 toColex.injective]
  exact card_le_card fun s hs ↦
    let ⟨A, hA, hAs⟩ := mem_image.mp hs; hAs ▸ mem_colexSpace_iff.mpr (h𝒜 hA)

private lemma eq_initSegFin_of_isInitSeg {n r : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : Colex.IsInitSeg 𝒞 r) : 𝒞 = initSegFin n r #𝒞 := by
  have hc : #𝒞 = #(initSegFin n r #𝒞) := (card_initSegFin (card_le_colexSpace h𝒞.1)).symm
  exact (h𝒞.total (initSegFin_isInitSeg n r #𝒞)).elim
    (fun h ↦ eq_of_subset_of_card_le h hc.ge) (fun h ↦ (eq_of_subset_of_card_le h hc.le).symm)

private def zeroNotMemTrace {m : ℕ} (𝒞 : Finset (Finset (Fin (m + 1)))) :
    Finset (Finset (Fin m)) := univ.filter fun B ↦ B.map (Fin.succEmb m) ∈ 𝒞

private def zeroMemTrace {m : ℕ} (𝒞 : Finset (Finset (Fin (m + 1)))) :
    Finset (Finset (Fin m)) := univ.filter fun B ↦ insert 0 (B.map (Fin.succEmb m)) ∈ 𝒞

private lemma zero_notMem_map_succ {m : ℕ} (B : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ B.map (Fin.succEmb m) := fun hz ↦
  let ⟨y, hy⟩ := mem_map.mp hz; Fin.succ_ne_zero y hy.2

private lemma exists_map_succ_eq {m : ℕ} {A : Finset (Fin (m + 1))}
    (hzA : (0 : Fin (m + 1)) ∉ A) : ∃ B : Finset (Fin m), B.map (Fin.succEmb m) = A :=
  ⟨univ.filter fun i : Fin m ↦ Fin.succEmb m i ∈ A, by
    ext y; rw [mem_map]; refine ⟨fun ⟨_, hi, heq⟩ ↦ heq ▸ (mem_filter.mp hi).2, fun hy ↦ ?_⟩
    have hy0 : y ≠ 0 := fun h ↦ hzA (h ▸ hy)
    exact ⟨y.pred hy0, mem_filter.mpr ⟨mem_univ _, by simpa [Fin.succ_pred] using hy⟩,
      Fin.succ_pred y hy0⟩⟩

private lemma zeroTraces_card_and_shadow {m r : ℕ} (hr : 1 ≤ r)
    {𝒞 : Finset (Finset (Fin (m + 1)))} (h𝒞 : Colex.IsInitSeg 𝒞 r) :
    #𝒞 = #(zeroNotMemTrace 𝒞) + #(zeroMemTrace 𝒞) ∧
    (zeroNotMemTrace 𝒞 : Set (Finset (Fin m))).Sized r ∧
    (zeroMemTrace 𝒞 : Set (Finset (Fin m))).Sized (r - 1) ∧
    ∂ (zeroNotMemTrace 𝒞) ⊆ zeroMemTrace 𝒞 ∧
    #(zeroMemTrace 𝒞) + #(∂ (zeroMemTrace 𝒞)) ≤ #(∂ 𝒞) := by
  let f : Fin m ↪ Fin (m + 1) := Fin.succEmb m
  have hinj₀ : Function.Injective (fun B : Finset (Fin m) ↦ B.map f) := map_injective f
  have hinj₁ : Function.Injective (fun B : Finset (Fin m) ↦ insert 0 (B.map f)) :=
    fun B₁ B₂ h ↦ hinj₀ <| by
      have h' := congrArg (·.erase 0) h
      rwa [erase_insert (zero_notMem_map_succ B₁), erase_insert (zero_notMem_map_succ B₂)] at h'
  have himg₀ : (zeroNotMemTrace 𝒞).image (·.map f) = 𝒞.filter fun A ↦ (0 : Fin (m + 1)) ∉ A := by
    ext A; simp only [mem_image, mem_filter, zeroNotMemTrace, mem_univ, true_and]
    exact ⟨fun ⟨B, hB, hBA⟩ ↦ ⟨hBA ▸ hB, hBA ▸ zero_notMem_map_succ B⟩,
      fun ⟨hA, hz⟩ ↦ let ⟨B, hB⟩ := exists_map_succ_eq hz; ⟨B, hB.symm ▸ hA, hB⟩⟩
  have himg₁ : (zeroMemTrace 𝒞).image (fun B ↦ insert 0 (B.map f)) =
      𝒞.filter fun A ↦ (0 : Fin (m + 1)) ∈ A := by
    ext A; simp only [mem_image, mem_filter, zeroMemTrace, mem_univ, true_and]
    refine ⟨fun ⟨B, hB, hBA⟩ ↦ ⟨hBA ▸ hB, hBA ▸ mem_insert_self 0 _⟩, fun ⟨hA, hz⟩ ↦ ?_⟩
    obtain ⟨B, hB⟩ := exists_map_succ_eq (notMem_erase 0 A)
    exact ⟨B, by rwa [hB, insert_erase hz], by rw [hB, insert_erase hz]⟩
  refine ⟨?_, fun B hB ↦ by rw [← card_map f]; exact h𝒞.1 (mem_filter.mp (mem_coe.mp hB)).2,
    fun B hB ↦ ?_, fun C hC ↦ ?_, ?_⟩
  · rw [← card_image_of_injective _ hinj₀, himg₀, ← card_image_of_injective _ hinj₁, himg₁]
    exact (card_filter_add_card_filter_not (s := 𝒞)
      (p := fun A ↦ (0 : Fin (m + 1)) ∈ A)).symm.trans (add_comm _ _)
  · have hc := h𝒞.1 (mem_filter.mp (mem_coe.mp hB)).2
    rw [card_insert_of_notMem (zero_notMem_map_succ B), card_map] at hc; omega
  · obtain ⟨B, hB, x, hxB, rfl⟩ := mem_shadow_iff.mp hC; have hBC := (mem_filter.mp hB).2
    have hlt : toColex (insert 0 ((B.map f).erase (f x))) < toColex (B.map f) := by
      rw [Colex.toColex_lt_toColex_iff_exists_forall_lt]
      exact ⟨f x, mem_map.mpr ⟨x, hxB, rfl⟩, by simp [f, Fin.succ_ne_zero], fun b hb hbs ↦
        (mem_insert.mp hb).elim (· ▸ Fin.succ_pos x) fun hb' ↦ absurd (mem_of_mem_erase hb') hbs⟩
    have hcard_eq : #(insert 0 ((B.map f).erase (f x))) = r := by
      rw [card_insert_of_notMem (fun hz ↦ zero_notMem_map_succ B (erase_subset _ _ hz)),
        card_erase_of_mem (mem_map.mpr ⟨x, hxB, rfl⟩), h𝒞.1 hBC]; omega
    exact mem_filter.mpr ⟨mem_univ _, by simpa [f, map_erase] using h𝒞.2 hBC ⟨hlt, hcard_eq⟩⟩
  · have h𝒮₀ : (zeroMemTrace 𝒞).image (·.map f) ⊆ ∂ 𝒞 := fun _ hT ↦
      let ⟨B, hB, hBT⟩ := mem_image.mp hT; hBT ▸ by
        simpa [erase_insert (zero_notMem_map_succ B)] using
          erase_mem_shadow (mem_filter.mp hB).2 (mem_insert_self 0 _)
    have h𝒮₁ : (∂ (zeroMemTrace 𝒞)).image (fun C ↦ insert 0 (C.map f)) ⊆ ∂ 𝒞 := fun _ hT ↦ by
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
      obtain ⟨B, hB, x, hxB, rfl⟩ := mem_shadow_iff.mp hC
      simpa [f, map_erase, erase_insert_of_ne (Fin.succ_ne_zero x).symm] using
        erase_mem_shadow (mem_filter.mp hB).2 (mem_insert_of_mem (mem_map.mpr ⟨x, hxB, rfl⟩))
    have hdisj : Disjoint ((zeroMemTrace 𝒞).image (·.map f))
        ((∂ (zeroMemTrace 𝒞)).image (fun C ↦ insert 0 (C.map f))) :=
      disjoint_left.mpr fun _ h₀ h₁ ↦ let ⟨B, hB⟩ := mem_image.mp h₀
        let ⟨C, hC⟩ := mem_image.mp h₁; zero_notMem_map_succ B (hB.2 ▸ hC.2 ▸ mem_insert_self 0 _)
    rw [← card_image_of_injective _ hinj₀, ← card_image_of_injective _ hinj₁,
      ← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset h𝒮₀ h𝒮₁)

private lemma zeroNotMemTrace_nonempty_shadow_ge {m r : ℕ}
    {𝒞 : Finset (Finset (Fin (m + 1)))} (h𝒞 : Colex.IsInitSeg 𝒞 r)
    (hne : (zeroNotMemTrace 𝒞).Nonempty) (hr2 : 2 ≤ r) : (r + 1).choose (r - 1) ≤ #(∂ 𝒞) := by
  let f : Fin m ↪ Fin (m + 1) := Fin.succEmb m; obtain ⟨B₀, hB₀⟩ := hne
  let U : Finset (Fin (m + 1)) := attachFin (range (r + 1)) fun _ ha ↦ by
    have := h𝒞.1 (mem_filter.mp hB₀).2
    have hrm : r ≤ m := by rw [card_map] at this; simpa [← this] using card_le_univ B₀
    rw [mem_range] at ha; omega
  have hUcard : #U = r + 1 := by simp [U]
  have hpow_sub : U.powersetCard r ⊆ 𝒞 := fun T hT ↦ by
    rw [mem_powersetCard] at hT
    rcases eq_or_lt_of_le (show toColex T ≤ toColex (B₀.map f) from by
      by_contra hnot; push Not at hnot
      obtain ⟨k, hkT, hkB, hkmax⟩ := Colex.toColex_lt_toColex_iff_exists_forall_lt.mp hnot
      have hBU : B₀.map f ⊆ U.erase 0 := fun a ha ↦ mem_erase.mpr
        ⟨fun h0 ↦ zero_notMem_map_succ B₀ (h0 ▸ ha), (em (a ∈ T)).elim (fun haT ↦ hT.1 haT)
          fun haT ↦ (mem_attachFin _).mpr (mem_range.mpr ((Fin.lt_def.mp (hkmax a ha haT)).trans
            (mem_range.mp ((mem_attachFin _).mp (hT.1 hkT)))))⟩
      have hBeq := eq_of_subset_of_card_le hBU (by
        rw [card_erase_of_mem (by simp [U]), hUcard, h𝒞.1 (mem_filter.mp hB₀).2]; omega)
      have hk0 : k = 0 := by_contra fun hkne ↦ hkB (hBeq ▸ mem_erase.mpr ⟨hkne, hT.1 hkT⟩)
      obtain ⟨a, haB, haT⟩ := not_subset.mp fun (hsub : B₀.map f ⊆ T) ↦ hkB
        ((eq_of_subset_of_card_le hsub (by rw [h𝒞.1 (mem_filter.mp hB₀).2, hT.2])) ▸ hkT)
      exact Fin.not_lt_zero _ (hk0 ▸ hkmax a haB haT)) with heq | hlt
    · exact (toColex_inj.mp heq) ▸ (mem_filter.mp hB₀).2
    · exact h𝒞.2 (mem_filter.mp hB₀).2 ⟨hlt, hT.2⟩
  calc (r + 1).choose (r - 1) = #(U.powersetCard (r - 1)) := by rw [card_powersetCard, hUcard]
    _ ≤ #(∂ 𝒞) := card_le_card fun B hB ↦ by
      rw [mem_powersetCard] at hB
      obtain ⟨a, haU, haB⟩ := exists_mem_notMem_of_card_lt_card
        (show #B < #U from by rw [hUcard, hB.2]; omega)
      exact mem_shadow_iff_insert_mem.mpr ⟨a, haB, hpow_sub (mem_powersetCard.mpr
        ⟨insert_subset haU hB.1, by rw [card_insert_of_notMem haB, hB.2]; omega⟩)⟩

private lemma kruskal_katona_real_fin :
    ∀ (n : ℕ) {r : ℕ}, 1 ≤ r → ∀ {x : ℝ}, (r : ℝ) ≤ x →
      ∀ {𝒜 : Finset (Finset (Fin n))}, (𝒜 : Set (Finset (Fin n))).Sized r →
        Ring.choose x r ≤ (#𝒜 : ℝ) → Ring.choose x (r - 1) ≤ (#(∂ 𝒜) : ℝ)
  | 0, r, hr, x, hx, 𝒜, h𝒜, hcard => by
    have hpos := chooseReal_pos hr (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : r - 1 < r)) hx)
    obtain ⟨A, hA⟩ := card_pos.mp (by exact_mod_cast hpos.trans_le hcard)
    have := (h𝒜 hA).symm.trans (card_eq_zero.mpr (eq_empty_of_forall_notMem fun a ↦ Fin.elim0 a))
    omega
  | m + 1, r, hr, x, hx, 𝒜, h𝒜, hcard => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, Ring.choose_zero_right]
      rw [Nat.zero_add, Nat.cast_one] at hx; rw [Nat.zero_add, Ring.choose_one_right] at hcard
      obtain ⟨A, hA⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < (#𝒜 : ℝ)))
      obtain ⟨a, ha⟩ := card_pos.mp (by rw [h𝒜 hA]; omega)
      exact_mod_cast card_pos.mpr ⟨A.erase a, erase_mem_shadow hA ha⟩
    | succ k =>
      let 𝒞 := initSegFin (m + 1) (k + 2) #𝒜
      have h𝒞 := initSegFin_isInitSeg (m + 1) (k + 2) #𝒜
      have h𝒞card : #𝒞 = #𝒜 := card_initSegFin (card_le_colexSpace h𝒜)
      suffices Ring.choose x (k + 1) ≤ (#(∂ 𝒞) : ℝ) by
        rw [Nat.add_sub_cancel]
        exact this.trans (Nat.cast_le.mpr (kruskal_katona h𝒜 h𝒞card.le h𝒞))
      have h𝒞_le : Ring.choose x (k + 2) ≤ (#𝒞 : ℝ) := by simpa [h𝒞card] using hcard
      obtain ⟨hsplit, h𝒞₀_sz, h𝒞₁_sz, hshad₀_sub, hshad_𝒞⟩ :=
        zeroTraces_card_and_shadow (by omega : 1 ≤ k + 2) h𝒞
      let 𝒞₀ := zeroNotMemTrace 𝒞; let 𝒞₁ := zeroMemTrace 𝒞
      by_cases hcase_big : x < ((k + 3 : ℕ) : ℝ) ∧ 𝒞₀.Nonempty
      · have hbig : (k + 3).choose (k + 1) ≤ #(∂ 𝒞) := by
          simpa [Nat.add_sub_cancel] using
            zeroNotMemTrace_nonempty_shadow_ge h𝒞 hcase_big.2 (by omega : 2 ≤ k + 2)
        have hlt := chooseReal_strictMonoOn (r := k + 1) (by omega)
          (Set.mem_Ici.mpr ((Nat.cast_le.mpr (by omega : k + 1 - 1 ≤ k + 2)).trans hx))
          (Set.mem_Ici.mpr (Nat.cast_le.mpr (by omega : k + 1 - 1 ≤ k + 3))) hcase_big.1
        dsimp only at hlt; rw [Ring.choose_natCast] at hlt
        exact hlt.le.trans (Nat.cast_le.mpr hbig)
      · have hc₁_ge : Ring.choose (x - 1) (k + 1) ≤ (#𝒞₁ : ℝ) := by
          by_cases hx_lt : x < ((k + 3 : ℕ) : ℝ)
          · have hc₀ : #𝒞₀ = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
              fun h ↦ hcase_big ⟨hx_lt, h⟩)
            have h1 : (#𝒞 : ℝ) = (#𝒞₁ : ℝ) := by exact_mod_cast (by linarith : #𝒞 = #𝒞₁)
            exact (chooseReal_pred_le_self (by omega : 1 ≤ k + 2) hx).trans (by linarith)
          · by_cases hcase : Ring.choose (x - 1) (k + 2) ≤ (#𝒞₀ : ℝ)
            · have ih₀ := kruskal_katona_real_fin m (by omega : 1 ≤ k + 2)
                (by push_cast at hx_lt ⊢; linarith) h𝒞₀_sz hcase
              rw [show k + 2 - 1 = k + 1 by omega] at ih₀
              exact ih₀.trans (Nat.cast_le.mpr (card_le_card hshad₀_sub))
            · push Not at hcase
              have hsplit_real : (#𝒞 : ℝ) = (#𝒞₀ : ℝ) + (#𝒞₁ : ℝ) := by exact_mod_cast hsplit
              have hp1 := chooseReal_pascal x (k + 1); linarith
        have ih₁ := kruskal_katona_real_fin m (by omega : 1 ≤ k + 1)
          (by push_cast at hx ⊢; linarith) h𝒞₁_sz hc₁_ge
        rw [Nat.add_sub_cancel] at ih₁
        have hshad_real : (#𝒞₁ : ℝ) + (#(∂ 𝒞₁) : ℝ) ≤ (#(∂ 𝒞) : ℝ) := by exact_mod_cast hshad_𝒞
        rw [chooseReal_pascal x k]; linarith

private lemma mem_shadow_iff_singleton {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} {B : Finset α} : B ∈ ∂ 𝒜 ↔ ∃ A ∈ 𝒜, B ∈ ∂ {A} := by
  simp only [mem_shadow_iff, mem_singleton, exists_eq_left]

private lemma mem_shadow_singleton_emb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {A : Finset α} {B : Finset β} :
    B ∈ ∂ {A.map f} ↔ ∃ B₀ ∈ ∂ {A}, B₀.map f = B := by
  simp only [mem_shadow_iff, mem_singleton, exists_eq_left]; constructor
  · rintro ⟨x, hx, rfl⟩; obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact ⟨A.erase a, ⟨a, ha, rfl⟩, map_erase f A a⟩
  · rintro ⟨B₀, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨f a, mem_map.mpr ⟨a, ha, rfl⟩, (map_erase f A a).symm⟩

private lemma pre_map_eq {α : Type*} [DecidableEq α] (U : Finset α)
    (e : ↥U ≃ Fin (Fintype.card ↥U)) {S : Finset α} (hSU : S ⊆ U) :
    ((S.subtype (· ∈ U)).map e.toEmbedding).map
      ⟨fun k ↦ (e.symm k).val, Subtype.val_injective.comp e.symm.injective⟩ = S := by
  ext a; simp only [mem_map, mem_subtype, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨b, hbS, rfl⟩, h⟩ ↦ h ▸ by simpa using hbS,
    fun ha ↦ ⟨e ⟨a, hSU ha⟩, ⟨⟨a, hSU ha⟩, ha, rfl⟩, by simp⟩⟩

/-- **Lovász's Real-Valued Kruskal–Katona Theorem**: if `1 ≤ r ≤ x`, `𝒜` is an `r`-uniform
finite family of finite sets, and `Ring.choose x r ≤ (#𝒜 : ℝ)`, then
`Ring.choose x (r - 1) ≤ (#(∂ 𝒜) : ℝ)`. -/
theorem kruskal_katona_real {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    {x : ℝ} (hx : (r : ℝ) ≤ x) {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (hcard : Ring.choose x r ≤ (#𝒜 : ℝ)) :
    Ring.choose x (r - 1) ≤ (#(∂ 𝒜) : ℝ) := by
  let U : Finset α := 𝒜.biUnion id; let e := Fintype.equivFin ↥U
  let f : Fin (Fintype.card ↥U) ↪ α :=
    ⟨fun k ↦ (e.symm k).val, Subtype.val_injective.comp e.symm.injective⟩
  let pre (S : Finset α) := (S.subtype (· ∈ U)).map e.toEmbedding
  have hsub_U {S : Finset α} (hS : S ∈ 𝒜) : S ⊆ U := subset_biUnion_of_mem id hS
  have hinj : (𝒜 : Set (Finset α)).InjOn pre := fun S₁ h₁ S₂ h₂ h ↦ by
    rw [← pre_map_eq U e (hsub_U (mem_coe.mp h₁)), ← pre_map_eq U e (hsub_U (mem_coe.mp h₂))]
    exact congrArg (·.map f) h
  have hres := kruskal_katona_real_fin (Fintype.card ↥U) hr hx (fun _ hA' ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    dsimp only [pre]; rw [← card_map f, pre_map_eq U e (hsub_U hS)]; exact h𝒜 hS)
    ((card_image_of_injOn hinj).symm ▸ hcard)
  have hsub : (∂ (𝒜.image pre)).image (·.map f) ⊆ ∂ 𝒜 := fun _ hT ↦ by
    obtain ⟨B', hB', rfl⟩ := mem_image.mp hT
    obtain ⟨S', hS', hB'S'⟩ := mem_shadow_iff_singleton.mp hB'
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
    exact mem_shadow_iff_singleton.mpr ⟨S, hS, (pre_map_eq U e (hsub_U hS)) ▸
      (mem_shadow_singleton_emb f).mpr ⟨B', hB'S', rfl⟩⟩
  exact hres.trans (Nat.cast_le.mpr
    ((card_image_of_injective _ (map_injective f)).symm.trans_le (card_le_card hsub)))

end RealBinomialAndOneD

section MultidimensionalRealAnalysis

open scoped Topology

private lemma sub_cast_pos_of_mem_range {i m : ℕ} (hi : i ∈ range m) {t : ℝ}
    (ht : ((m - 1 : ℕ) : ℝ) < t) : (0 : ℝ) < t - i :=
  sub_pos.mpr ((Nat.cast_le.mpr (Nat.le_sub_one_of_lt (mem_range.mp hi))).trans_lt ht)

private lemma chooseReal_hasDerivAt {r : ℕ} {t : ℝ} (ht : ((r - 1 : ℕ) : ℝ) < t) :
    HasDerivAt (fun x : ℝ ↦ Ring.choose x r)
      (Ring.choose t r * ∑ i ∈ range r, (t - i)⁻¹) t := by
  have hprod : HasDerivAt (fun x : ℝ ↦ ∏ i ∈ range r, (x - (i : ℝ)))
      (∑ i ∈ range r, (∏ j ∈ (range r).erase i, (t - (j : ℝ))) • (1 : ℝ)) t :=
    HasDerivAt.fun_finsetProd fun i _ ↦ (hasDerivAt_id t).sub_const (i : ℝ)
  rw [show (fun x : ℝ ↦ Ring.choose x r) = fun x : ℝ ↦ (∏ i ∈ range r, (x - i)) / r.factorial
    from funext fun x ↦ chooseReal_eq_prod x r]
  convert hprod.div_const (r.factorial : ℝ) using 1
  rw [chooseReal_eq_prod, div_mul_eq_mul_div, mul_sum]
  refine congrArg (· / (r.factorial : ℝ)) (sum_congr rfl fun i hi ↦ ?_)
  have : t - (i : ℝ) ≠ 0 := (sub_cast_pos_of_mem_range hi ht).ne'
  rw [smul_eq_mul, mul_one, ← mul_prod_erase (range r) (fun j ↦ t - (j : ℝ)) hi]; field_simp

private noncomputable def chooseOrderIso (r : ℕ) (hr : 1 ≤ r) :
    Set.Ici (r : ℝ) ≃o Set.Ici (1 : ℝ) :=
  let hr' : ((r - 1 : ℕ) : ℝ) ≤ r := Nat.cast_le.mpr (Nat.sub_le r 1)
  let f : Set.Ici (r : ℝ) → Set.Ici (1 : ℝ) := fun t ↦
    ⟨Ring.choose t.val r, (chooseReal_self r) ▸ (chooseReal_strictMonoOn hr).monotoneOn
      (Set.mem_Ici.mpr hr') (Set.mem_Ici.mpr (hr'.trans t.property)) t.property⟩
  have hf : StrictMono f := fun a b hab ↦ chooseReal_strictMonoOn hr
    (Set.mem_Ici.mpr (hr'.trans a.property)) (Set.mem_Ici.mpr (hr'.trans b.property)) hab
  { toEquiv := Equiv.ofBijective f ⟨hf.injective, fun y ↦
      let ⟨t, ht, hty⟩ := chooseReal_surjOn hr y.property; ⟨⟨t, ht⟩, Subtype.ext hty⟩⟩
    map_rel_iff' := fun {_ _} ↦ hf.le_iff_le }

private noncomputable def tau (r : ℕ) (hr : 1 ≤ r) (u : ℝ) : ℝ :=
  if hu : 1 ≤ u then ((chooseOrderIso r hr).symm ⟨u, hu⟩).val else (r : ℝ)

private lemma choose_tau {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 1 ≤ u) :
    Ring.choose (tau r hr u) r = u := by
  simp only [tau, hu, ↓reduceDIte]
  exact congrArg Subtype.val ((chooseOrderIso r hr).apply_symm_apply ⟨u, hu⟩)

private lemma tau_choose {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : (r : ℝ) ≤ t) :
    tau r hr (Ring.choose t r) = t := by
  have hc1 : 1 ≤ Ring.choose t r := ((chooseOrderIso r hr) ⟨t, ht⟩).property
  simp only [tau, hc1, ↓reduceDIte]
  exact congrArg Subtype.val ((chooseOrderIso r hr).symm_apply_apply ⟨t, ht⟩)

private lemma tau_one {r : ℕ} (hr : 1 ≤ r) : tau r hr 1 = r := by
  simpa [chooseReal_self r] using tau_choose hr (le_refl (r : ℝ))

private lemma tau_strictMonoOn {r : ℕ} (hr : 1 ≤ r) : StrictMonoOn (tau r hr) (Set.Ici 1) :=
  fun _ ha _ hb hab ↦ by
    rw [Set.mem_Ici] at ha hb; simp only [tau, ha, hb, ↓reduceDIte]
    exact (chooseOrderIso r hr).symm.strictMono (Subtype.mk_lt_mk.mpr hab)

private lemma tau_gt {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 1 < u) : (r : ℝ) < tau r hr u :=
  tau_one hr ▸ tau_strictMonoOn hr (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu

private lemma tau_continuousOn {r : ℕ} (hr : 1 ≤ r) : ContinuousOn (tau r hr) (Set.Ici 1) :=
  continuousOn_iff_continuous_domRestrict.mpr <| (continuous_subtypeVal.comp
    (chooseOrderIso r hr).symm.continuous).congr fun x ↦ by
      have hx : 1 ≤ (x : ℝ) := x.property; simp [tau, hx]

private lemma tau_hasDerivAt {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (tau r hr)
      (Ring.choose (tau r hr u) r * ∑ i ∈ range r, (tau r hr u - i)⁻¹)⁻¹ u := by
  have ht' : ((r - 1 : ℕ) : ℝ) < tau r hr u :=
    (Nat.cast_le.mpr (Nat.sub_le r 1)).trans_lt (tau_gt hr hu)
  have hd_pos := mul_pos (chooseReal_pos hr ht') (sum_pos
    (fun i hi ↦ inv_pos.mpr (sub_cast_pos_of_mem_range hi ht')) ⟨0, mem_range.mpr hr⟩)
  exact HasDerivAt.of_local_left_inverse ((tau_continuousOn hr).continuousAt (Ici_mem_nhds hu))
    (chooseReal_hasDerivAt ht') hd_pos.ne'
    (Filter.eventually_of_mem (Ici_mem_nhds hu) fun _ hy ↦ choose_tau hr hy)

private noncomputable def psi (r : ℕ) (hr : 1 ≤ r) (u : ℝ) : ℝ :=
  if u ≤ 1 then (r : ℝ) * u else Ring.choose (tau r hr u) (r - 1)

private lemma psi_of_le_one {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : u ≤ 1) :
    psi r hr u = (r : ℝ) * u := by simp [psi, hu]

private lemma psi_zero {r : ℕ} (hr : 1 ≤ r) : psi r hr 0 = 0 := by simp [psi]

private lemma psi_of_one_le {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 1 ≤ u) :
    psi r hr u = Ring.choose (tau r hr u) (r - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [psi, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, mul_one, tau_one,
      Nat.add_sub_cancel, Ring.choose_natCast, Nat.choose_succ_self_right]
  · simp [psi, not_le.mpr hlt]

private lemma psi_choose {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : (r : ℝ) ≤ t) :
    psi r hr (Ring.choose t r) = Ring.choose t (r - 1) := by
  have h1 : 1 ≤ Ring.choose t r := ((chooseOrderIso r hr) ⟨t, ht⟩).property
  rw [psi_of_one_le hr h1, tau_choose hr ht]

private lemma psi_pos {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) : 0 < psi r hr u := by
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [psi_of_le_one hr hu1]; positivity
  · rw [psi_of_one_le hr hu1.le]; rcases eq_or_lt_of_le hr with rfl | _
    · simp
    · exact chooseReal_pos (by omega) ((Nat.cast_le.mpr (by omega)).trans_lt (tau_gt hr hu1))

private lemma psi_continuousOn {r : ℕ} (hr : 1 ≤ r) : ContinuousOn (psi r hr) (Set.Ici 0) :=
  (Set.Icc_union_Ici_eq_Ici (zero_le_one : (0 : ℝ) ≤ 1)) ▸ ContinuousOn.union_of_isClosed
    ((continuous_const.mul continuous_id).continuousOn.congr fun _ hx ↦ psi_of_le_one hr hx.2)
    (((chooseReal_continuous (r - 1)).continuousOn.comp (tau_continuousOn hr)
      fun _ _ ↦ Set.mem_univ _).congr fun _ hx ↦ psi_of_one_le hr hx)
    isClosed_Icc isClosed_Ici

private lemma psi_strictMonoOn {r : ℕ} (hr2 : 2 ≤ r) :
    StrictMonoOn (psi r (by omega)) (Set.Ici 0) := by
  have hr : 1 ≤ r := by omega
  have hge1 : StrictMonoOn (psi r hr) (Set.Ici 1) := fun a ha b hb hab ↦ by
    rw [psi_of_one_le hr ha, psi_of_one_le hr hb]
    have hta : ((r - 1 - 1 : ℕ) : ℝ) ≤ tau r hr a := (Nat.cast_le.mpr (by omega)).trans
      ((tau_one hr).ge.trans ((tau_strictMonoOn hr).monotoneOn le_rfl ha ha))
    exact chooseReal_strictMonoOn (by omega) hta
      (hta.trans ((tau_strictMonoOn hr).monotoneOn ha hb hab.le)) (tau_strictMonoOn hr ha hb hab)
  intro a _ b hb hab
  rcases le_or_gt b 1 with hb1 | hb1
  · rw [psi_of_le_one hr (hab.le.trans hb1), psi_of_le_one hr hb1]; gcongr
  · rcases le_or_gt 1 a with ha1 | ha1
    · exact hge1 ha1 hb1.le hab
    · exact ((psi_of_le_one hr ha1.le).trans_lt ((mul_lt_mul_of_pos_left ha1
        (by positivity)).trans_eq (psi_of_le_one hr le_rfl).symm)).trans (hge1 le_rfl hb1.le hb1)

private lemma psi_ratio {r : ℕ} (hr2 : 2 ≤ r) {u : ℝ} (hu : 1 < u) :
    psi r (by omega) u / u = (r : ℝ) / (tau r (by omega) u - ((r - 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
  let t := tau (m + 1) (by omega) u
  have hb_pos : 0 < t - (m : ℝ) := by
    simpa [Nat.add_sub_cancel] using
      sub_pos.mpr ((Nat.cast_le.mpr (Nat.sub_le (m + 1) 1)).trans_lt (tau_gt (by omega) hu))
  have hsucc := chooseReal_succ t m
  rw [psi_of_one_le _ hu.le]; simp only [Nat.add_sub_cancel]
  rw [div_eq_div_iff (by linarith) hb_pos.ne', mul_comm (Ring.choose t m), ← hsucc,
    choose_tau _ hu.le]
  push_cast; rfl

private lemma tau_inv_sum_pos {r : ℕ} (hr2 : 2 ≤ r) {t : ℝ} (ht : (r : ℝ) < t) :
    0 < ∑ i ∈ range (r - 1), (t - i)⁻¹ :=
  sum_pos (fun i hi ↦ inv_pos.mpr (sub_cast_pos_of_mem_range hi
    ((Nat.cast_le.mpr (by omega : r - 1 - 1 ≤ r)).trans_lt ht))) ⟨0, mem_range.mpr (by omega)⟩

private noncomputable def psiDeriv (r : ℕ) (t : ℝ) : ℝ :=
  (r : ℝ) / ((t - ((r - 1 : ℕ) : ℝ)) + (∑ i ∈ range (r - 1), (t - i)⁻¹)⁻¹)

private lemma psi_hasDerivAt {r : ℕ} (hr2 : 2 ≤ r) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (psi r (by omega)) (psiDeriv r (tau r (by omega) u)) u := by
  have hr : 1 ≤ r := by omega
  let t := tau r hr u; have hgt := tau_gt hr hu
  have ht1 : ((r - 1 - 1 : ℕ) : ℝ) < t := (Nat.cast_le.mpr (by omega)).trans_lt hgt
  refine (((chooseReal_hasDerivAt (r := r - 1) ht1).comp u
    (tau_hasDerivAt hr hu)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun _ hv ↦
      psi_of_one_le hr hv.le)).congr_deriv ?_
  let A := ∑ i ∈ range (r - 1), (t - i)⁻¹; let b := t - ((r - 1 : ℕ) : ℝ)
  have hb_pos : 0 < b := sub_pos.mpr ((Nat.cast_le.mpr (Nat.sub_le r 1)).trans_lt hgt)
  have hA_pos : 0 < A := tau_inv_sum_pos hr2 hgt
  have hsum : ∑ i ∈ range r, (t - i)⁻¹ = A + b⁻¹ := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]; rw [sum_range_succ]
  have hch_eq : Ring.choose t (r - 1) = (r : ℝ) * Ring.choose t r / b := by
    have hrat := psi_ratio hr2 hu
    rw [psi_of_one_le hr hu.le, div_eq_div_iff (by linarith) hb_pos.ne'] at hrat
    rw [eq_div_iff hb_pos.ne', choose_tau hr hu.le]; linarith
  have hct_ne : Ring.choose t r ≠ 0 := by rw [choose_tau hr hu.le]; linarith
  dsimp only [t]; rw [hsum, hch_eq]
  change ((r : ℝ) * Ring.choose t r / b * A) * (Ring.choose t r * (A + b⁻¹))⁻¹ =
    (r : ℝ) / (b + A⁻¹)
  field_simp

private noncomputable def psiK (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (v : ℝ) : ℝ :=
  (psi r hr (v ^ (1 / (k : ℝ)))) ^ k

private noncomputable def psiKDeriv (r k : ℕ) (t : ℝ) : ℝ :=
  ((r : ℝ) / (t - ((r - 1 : ℕ) : ℝ))) ^ (k - 1) * psiDeriv r t

private lemma psiK_zero {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) : psiK r hr k 0 = 0 := by
  rw [psiK, one_div, Real.zero_rpow (by positivity), psi_zero hr, zero_pow (by omega)]

private lemma psiK_one {r : ℕ} (hr : 1 ≤ r) (v : ℝ) : psiK r hr 1 v = psi r hr v := by simp [psiK]

private lemma psiK_of_mem_Icc {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k)
    {v : ℝ} (hv : v ∈ Set.Icc 0 1) : psiK r hr k v = (r : ℝ) ^ k * v := by
  rw [psiK, psi_of_le_one hr (Real.rpow_le_one hv.1 hv.2 (by positivity)), mul_pow,
    ← Real.rpow_natCast (v ^ (1 / (k : ℝ))) k, ← Real.rpow_mul hv.1,
    one_div_mul_cancel (by positivity), Real.rpow_one]

private lemma psiK_continuousOn {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ContinuousOn (psiK r hr k) (Set.Ici 0) :=
  ((psi_continuousOn hr).comp
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
    fun _ hv ↦ Real.rpow_nonneg hv _).pow k

private lemma psiK_monotoneOn {r : ℕ} (hr2 : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    MonotoneOn (psiK r (by omega) k) (Set.Ici 0) := fun a ha b hb hab ↦
  pow_le_pow_left₀ ((Real.rpow_nonneg ha _).eq_or_lt.elim (fun h ↦ h ▸ (psi_zero _).ge)
    (fun h ↦ (psi_pos _ h).le)) ((psi_strictMonoOn hr2).monotoneOn (Real.rpow_nonneg ha _)
      (Real.rpow_nonneg hb _) (Real.rpow_le_rpow ha hab (by positivity))) k

private lemma psiK_hasDerivAt {r : ℕ} (hr2 : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 1 < v) :
    HasDerivAt (psiK r (by omega) k)
      (psiKDeriv r k (tau r (by omega) (v ^ (1 / (k : ℝ))))) v := by
  have hr : 1 ≤ r := by omega
  let u := v ^ (1 / (k : ℝ))
  have hu1 : 1 < u := Real.one_lt_rpow hv (by positivity); have hvpos : 0 < v := by linarith
  have huk : u ^ k = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hvpos.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  refine (((psi_hasDerivAt hr2 hu1).comp v
    ((hasDerivAt_id v).rpow_const (Or.inl hvpos.ne'))).pow k).congr_deriv ?_
  have hvpow : v ^ (1 / (k : ℝ) - 1) = u / (u * u ^ (k - 1)) := by
    rw [Real.rpow_sub hvpos, Real.rpow_one, show v ^ (1 / (k : ℝ)) = u from rfl, ← huk,
      ← pow_succ', Nat.sub_add_cancel hk]
  dsimp only [Function.comp_apply, id_eq]
  rw [hvpow, one_mul, psiKDeriv, ← psi_ratio hr2 hu1, div_pow]; dsimp only [u]; field_simp

private lemma psiKDeriv_antitoneOn {r k : ℕ} (hr2 : 2 ≤ r) :
    AntitoneOn (psiKDeriv r k) (Set.Ioi (r : ℝ)) := fun t₁ ht₁ t₂ ht₂ hle ↦ by
  have ht1'' : ((r - 1 - 1 : ℕ) : ℝ) < t₁ := (Nat.cast_le.mpr (by omega)).trans_lt ht₁.out
  have hb1 : 0 < t₁ - ((r - 1 : ℕ) : ℝ) :=
    sub_pos.mpr ((Nat.cast_le.mpr (Nat.sub_le r 1)).trans_lt ht₁.out)
  have hb2 : 0 < t₂ - ((r - 1 : ℕ) : ℝ) := by linarith
  have hsum_le : ∑ i ∈ range (r - 1), (t₂ - i)⁻¹ ≤ ∑ i ∈ range (r - 1), (t₁ - i)⁻¹ :=
    sum_le_sum fun i hi ↦ inv_anti₀ (sub_cast_pos_of_mem_range hi ht1'') (sub_le_sub_right hle _)
  have hsum2 : 0 < ∑ i ∈ range (r - 1), (t₂ - i)⁻¹ := tau_inv_sum_pos hr2 (ht₁.out.trans_le hle)
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (by positivity) hb2.le)
      (div_le_div_of_nonneg_left (by positivity) hb1 (sub_le_sub_right hle _)) _)
    (div_le_div_of_nonneg_left (by positivity)
      (add_pos hb1 (inv_pos.mpr (hsum2.trans_le hsum_le)))
      (add_le_add (sub_le_sub_right hle _) (inv_anti₀ hsum2 hsum_le)))
    (div_nonneg (by positivity) (add_pos hb2 (inv_pos.mpr hsum2)).le)
    (pow_nonneg (div_nonneg (by positivity) hb1.le) _)

private lemma psiKDeriv_lt {r k : ℕ} (hr2 : 2 ≤ r) (hk : 1 ≤ k) {t : ℝ} (ht : (r : ℝ) < t) :
    psiKDeriv r k t < (r : ℝ) ^ k := by
  have hb1 : 1 < t - ((r - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hsum_pos := tau_inv_sum_pos hr2 ht
  calc psiKDeriv r k t ≤ (r : ℝ) ^ (k - 1) * psiDeriv r t := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith))
          (div_le_self (by positivity) hb1.le) _)
        (div_nonneg (by positivity) (by linarith [inv_pos.mpr hsum_pos]))
    _ < (r : ℝ) ^ (k - 1) * (r : ℝ) := mul_lt_mul_of_pos_left
        (div_lt_self (by positivity) (by linarith [inv_pos.mpr hsum_pos])) (by positivity)
    _ = (r : ℝ) ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]

private lemma psiK_concaveOn {r : ℕ} (hr2 : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    ConcaveOn ℝ (Set.Ici 0) (psiK r (by omega) k) := by
  have hr : 1 ≤ r := by omega
  have hconc1 : ConcaveOn ℝ (Set.Ici 1) (psiK r hr k) := AntitoneOn.concaveOn_of_deriv
    (convex_Ici 1) ((psiK_continuousOn hr k).mono (Set.Ici_subset_Ici.mpr zero_le_one))
    (by rw [interior_Ici]
        exact fun _ hv ↦ (psiK_hasDerivAt hr2 hk hv).differentiableAt.differentiableWithinAt)
    (by rw [interior_Ici]; intro v₁ hv₁ v₂ hv₂ hle
        rw [(psiK_hasDerivAt hr2 hk hv₁).deriv, (psiK_hasDerivAt hr2 hk hv₂).deriv]
        have hu1 := Real.one_lt_rpow hv₁ (by positivity : 0 < 1 / (k : ℝ))
        have hu2 := Real.one_lt_rpow hv₂ (by positivity : 0 < 1 / (k : ℝ))
        exact psiKDeriv_antitoneOn hr2 (tau_gt hr hu1) (tau_gt hr hu2)
          ((tau_strictMonoOn hr).monotoneOn hu1.le hu2.le
            (Real.rpow_le_rpow (by linarith [hv₁.out]) hle (by positivity))))
  have hslope1 {w : ℝ} (hw : 1 < w) :
      (psiK r hr k w - psiK r hr k 1) / (w - 1) ≤ (r : ℝ) ^ k := by
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (psiK r hr k) hw
      ((psiK_continuousOn hr k).mono fun _ hx ↦ zero_le_one.trans hx.1)
      (fun _ hv ↦ (psiK_hasDerivAt hr2 hk hv.1).differentiableAt.differentiableWithinAt)
    rw [← hce, (psiK_hasDerivAt hr2 hk hc.1).deriv]
    exact (psiKDeriv_lt hr2 hk (tau_gt hr (Real.one_lt_rpow hc.1 (by positivity)))).le
  have hlin {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
      (psiK r hr k v - psiK r hr k u) / (v - u) = (r : ℝ) ^ k := by
    rw [psiK_of_mem_Icc hr hk ⟨hu, huv.le.trans hv⟩, psiK_of_mem_Icc hr hk ⟨hu.trans huv.le, hv⟩]
    have : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'; field_simp
  refine concaveOn_of_slope_anti_adjacent (convex_Ici 0) fun {x y z} hx hz hxy hyz ↦ ?_
  rcases le_or_gt z 1 with hz1 | hz1
  · rw [hlin hx (hyz.le.trans hz1) hxy, hlin (hx.out.trans hxy.le) hz1 hyz]
  · rcases le_or_gt 1 x with hx1 | hx1
    · exact hconc1.slope_anti_adjacent hx1 hz1.le hxy hyz
    · rcases le_or_gt y 1 with hy1 | hy1
      · have hz_sub := (div_le_iff₀ (sub_pos.mpr hz1)).mp (hslope1 hz1)
        have h1y : psiK r hr k 1 - psiK r hr k y = (r : ℝ) ^ k * (1 - y) := by
          rw [psiK_of_mem_Icc hr hk ⟨zero_le_one, le_rfl⟩,
            psiK_of_mem_Icc hr hk ⟨hx.out.trans hxy.le, hy1⟩]; ring
        rw [hlin hx hy1 hxy, div_le_iff₀ (sub_pos.mpr hyz)]; linarith
      · have h12 := hconc1.slope_anti_adjacent (x := 1) (y := y) (z := z) le_rfl hz1.le hy1 hyz
        have h1x : psiK r hr k 1 - psiK r hr k x = (r : ℝ) ^ k * (1 - x) := by
          rw [psiK_of_mem_Icc hr hk ⟨zero_le_one, le_rfl⟩,
            psiK_of_mem_Icc hr hk ⟨hx, hx1.le⟩]; ring
        have hy1' := (div_le_iff₀ (sub_pos.mpr hy1)).mp (hslope1 hy1)
        exact h12.trans ((div_le_div_iff₀ (sub_pos.mpr hy1) (sub_pos.mpr hxy)).mpr (by nlinarith))

private noncomputable def logPsiExp (r : ℕ) (hr : 1 ≤ r) (s : ℝ) : ℝ :=
  Real.log (psi r hr (Real.exp s))

private lemma logPsiExp_convexOn {r : ℕ} (hr2 : 2 ≤ r) :
    ConvexOn ℝ (Set.Ici 0) (logPsiExp r (by omega)) := by
  have hr : 1 ≤ r := by omega
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (logPsiExp r hr)
      (1 - (1 + ∑ i ∈ range (r - 1),
        (tau r hr (Real.exp s) - ((r - 1 : ℕ) : ℝ)) / (tau r hr (Real.exp s) - i))⁻¹) s := by
    intro s hs; have hexp1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    refine ((psi_hasDerivAt hr2 hexp1).comp s (Real.hasDerivAt_exp s) |>.log
      (psi_pos hr (Real.exp_pos s)).ne').congr_deriv ?_
    let u := Real.exp s; let t := tau r hr u
    let b := t - ((r - 1 : ℕ) : ℝ); let A := ∑ i ∈ range (r - 1), (t - i)⁻¹
    have hb_pos : 0 < b := sub_pos.mpr
      ((Nat.cast_le.mpr (Nat.sub_le r 1)).trans_lt (tau_gt hr hexp1))
    have hA_pos : 0 < A := tau_inv_sum_pos hr2 (tau_gt hr hexp1)
    have hrat : u / psi r hr u = b / (r : ℝ) := by rw [← inv_div, psi_ratio hr2 hexp1, inv_div]
    change psiDeriv r t * u / psi r hr u = 1 - (1 + ∑ i ∈ range (r - 1), b / (t - i))⁻¹
    rw [mul_div_assoc, hrat, show ∑ i ∈ range (r - 1), b / (t - i) = b * A from by
      simp_rw [div_eq_mul_inv, ← mul_sum]; rfl]
    change ((r : ℝ) / (b + A⁻¹)) * (b / (r : ℝ)) = 1 - (1 + b * A)⁻¹; field_simp; ring
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (ContinuousOn.log ((psi_continuousOn hr).comp Real.continuous_exp.continuousOn
      fun s _ ↦ (Real.exp_pos s).le) fun s _ ↦ (psi_pos hr (Real.exp_pos s)).ne')
    (by rw [interior_Ici]
        exact fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]; intro s₁ hs₁ s₂ hs₂ hle; rw [(hderiv s₁ hs₁).deriv, (hderiv s₂ hs₂).deriv]
  have hexp1 := Real.one_lt_exp_iff.mpr hs₁; have hexp2 := Real.one_lt_exp_iff.mpr hs₂
  let t₁ := tau r hr (Real.exp s₁); let t₂ := tau r hr (Real.exp s₂)
  have htau := (tau_strictMonoOn hr).monotoneOn hexp1.le hexp2.le (Real.exp_le_exp.mpr hle)
  have ht1_sub : ((r - 1 - 1 : ℕ) : ℝ) < t₁ :=
    (Nat.cast_le.mpr (by omega : r - 1 - 1 ≤ r)).trans_lt (tau_gt hr hexp1)
  have hid (t : ℝ) (i : ℕ) (ht : t - (i : ℝ) ≠ 0) :
      (t - ((r - 1 : ℕ) : ℝ)) / (t - i) = 1 - (((r - 1 : ℕ) : ℝ) - i) / (t - i) := by
    field_simp; ring
  have hsum_le : ∑ i ∈ range (r - 1), (t₁ - ((r - 1 : ℕ) : ℝ)) / (t₁ - i) ≤
      ∑ i ∈ range (r - 1), (t₂ - ((r - 1 : ℕ) : ℝ)) / (t₂ - i) := sum_le_sum fun i hi ↦ by
    have hi' : (i : ℝ) ≤ ((r - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by have := mem_range.mp hi; omega)
    have hti1 := sub_cast_pos_of_mem_range hi ht1_sub
    rw [hid t₁ i hti1.ne', hid t₂ i (by linarith : t₂ - (i : ℝ) ≠ 0)]
    exact sub_le_sub_left
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hi') hti1 (sub_le_sub_right htau _)) 1
  have hden1 : 0 < 1 + ∑ i ∈ range (r - 1), (t₁ - ((r - 1 : ℕ) : ℝ)) / (t₁ - i) :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i hi ↦ div_nonneg
      (sub_nonneg.mpr ((Nat.cast_le.mpr (Nat.sub_le r 1)).trans (tau_gt hr hexp1).le))
      (sub_cast_pos_of_mem_range hi ht1_sub).le)
  exact sub_le_sub_left (inv_anti₀ hden1 (by gcongr)) 1

private lemma psi_mul_psiK_ge {r : ℕ} (hr2 : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k)
    {j U : ℝ} (hj : 1 ≤ j) (hjU : j ≤ U) :
    psiK r (by omega) (k + 1) U ≤ psi r (by omega) j * psiK r (by omega) k (U / j) := by
  have hr : 1 ≤ r := by omega
  have hUj : 1 ≤ U / j := (one_le_div (by linarith)).mpr hjU
  let s₁ := Real.log j; let s₂ := (1 / (k : ℝ)) * Real.log (U / j)
  let N : ℝ := ((k + 1 : ℕ) : ℝ); let a : ℝ := 1 / N; let b : ℝ := (k : ℝ) / N
  have hN_ne : N ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left ((logPsiExp_convexOn hr2).2
    (Real.log_nonneg hj : s₁ ∈ Set.Ici 0)
    (mul_nonneg (by positivity) (Real.log_nonneg hUj) : s₂ ∈ Set.Ici 0)
    (by positivity : 0 ≤ a) (by positivity : 0 ≤ b)
    (by dsimp only [a, b, N]; field_simp; push_cast; ring : a + b = 1)) (by positivity : 0 ≤ N)
  rw [show a • s₁ + b • s₂ = (1 / N) * Real.log U by
    simp only [smul_eq_mul, a, b, s₁, s₂]; rw [Real.log_div (by linarith) (by linarith)]
    field_simp; ring] at hmul
  have hU_pos : 0 < U ^ (1 / N) := Real.rpow_pos_of_pos (by linarith) _
  have hUj_pos : 0 < (U / j) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos (by linarith [hUj]) _
  have hL : N * logPsiExp r hr ((1 / N) * Real.log U) = Real.log (psiK r hr (k + 1) U) := by
    dsimp [logPsiExp, psiK, N]
    rw [mul_comm (1 / _) _, ← Real.rpow_def_of_pos (by linarith),
      ← Real.log_rpow (psi_pos hr hU_pos), Real.rpow_natCast]
  have hR : N * (a • logPsiExp r hr s₁ + b • logPsiExp r hr s₂) =
      Real.log (psi r hr j * psiK r hr k (U / j)) := by
    simp only [smul_eq_mul, a, b, logPsiExp, psiK]
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hN_ne, mul_div_cancel₀ _ hN_ne,
      one_mul, Real.exp_log (by linarith), show Real.exp s₂ = (U / j) ^ (1 / (k : ℝ)) from by
        dsimp only [s₂]; rw [mul_comm, ← Real.rpow_def_of_pos (by linarith [hUj])],
      ← Real.log_rpow (psi_pos hr hUj_pos), Real.rpow_natCast,
      ← Real.log_mul (psi_pos hr (by linarith)).ne' (pow_pos (psi_pos hr hUj_pos) k).ne']
  rw [hL, hR] at hmul; exact (Real.log_le_log_iff (pow_pos (psi_pos hr hU_pos) (k + 1))
    (mul_pos (psi_pos hr (by linarith)) (pow_pos (psi_pos hr hUj_pos) k))).mp hmul

end MultidimensionalRealAnalysis

section MultidimensionalKruskalKatona

private def projCoord {n d : ℕ} (i : Fin d) (S : Fin d → Finset (Fin n)) :
    Fin d → Finset (Fin n) := Function.update S i ∅

private def sliceAt {n d : ℕ} (i : Fin d) (P : Fin d → Finset (Fin n))
    (ℱ : Finset (Fin d → Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (ℱ.filter fun S ↦ projCoord i S = P).image fun S ↦ S i

private def compressCoord {n d : ℕ} (r : ℕ) (i : Fin d)
    (ℱ : Finset (Fin d → Finset (Fin n))) : Finset (Fin d → Finset (Fin n)) :=
  (ℱ.image (projCoord i)).biUnion fun P ↦
    (initSegFin n r #(sliceAt i P ℱ)).image (Function.update P i)

private def IsCoordCompressed {n d : ℕ} (r : ℕ) (ℱ : Finset (Fin d → Finset (Fin n)))
    (j : Fin d) : Prop :=
  ∀ S ∈ ℱ, ∀ B : Finset (Fin n), toColex B < toColex (S j) → #B = r →
    Function.update S j B ∈ ℱ

private lemma projCoord_update_self {n d : ℕ} {i : Fin d} {P : Fin d → Finset (Fin n)}
    (hPi : P i = ∅) (A : Finset (Fin n)) : projCoord i (Function.update P i A) = P := by
  rw [projCoord, Function.update_idem, Function.update_eq_self_iff.mpr hPi.symm]

private lemma mem_compressCoord {n d r : ℕ} {i : Fin d}
    {ℱ : Finset (Fin d → Finset (Fin n))} {S : Fin d → Finset (Fin n)} :
    S ∈ compressCoord r i ℱ ↔ projCoord i S ∈ ℱ.image (projCoord i) ∧
      S i ∈ initSegFin n r #(sliceAt i (projCoord i S) ℱ) := by
  rw [compressCoord, mem_biUnion]; constructor
  · rintro ⟨P, hP, hSP⟩; obtain ⟨A, hA, rfl⟩ := mem_image.mp hSP
    obtain ⟨S₀, hS₀, rfl⟩ := mem_image.mp hP
    have hp := projCoord_update_self (P := projCoord i S₀) (Function.update_self i ∅ S₀) A
    rw [hp, Function.update_self]; exact ⟨mem_image_of_mem _ hS₀, hA⟩
  · rintro ⟨hP, hA⟩; exact ⟨projCoord i S, hP, mem_image.mpr
      ⟨S i, hA, by rw [projCoord, Function.update_idem, Function.update_eq_self]⟩⟩

private lemma sized_compressCoord {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : ∀ S ∈ ℱ, ∀ j, #(S j) = r) :
    ∀ S ∈ compressCoord r i ℱ, ∀ j, #(S j) = r := fun S hS j ↦ by
  obtain ⟨hP, hSi⟩ := mem_compressCoord.mp hS; obtain ⟨S₀, hS₀, hS₀eq⟩ := mem_image.mp hP
  rcases eq_or_ne j i with rfl | hne
  · exact (initSegFin_isInitSeg n r _).1 hSi
  · exact (by simpa [projCoord, Function.update_of_ne hne] using
      (congrFun hS₀eq j).symm : S j = S₀ j) ▸ hℱ S₀ hS₀ j

private lemma card_sliceAt_eq {n d : ℕ} (i : Fin d) (P : Fin d → Finset (Fin n))
    (𝒢 : Finset (Fin d → Finset (Fin n))) :
    #(sliceAt i P 𝒢) = #{S ∈ 𝒢 | projCoord i S = P} :=
  card_image_of_injOn fun _ h₁ _ h₂ heq ↦ funext fun j ↦
    (eq_or_ne j i).elim (· ▸ heq) fun hne ↦ by
      simpa [projCoord, Function.update_of_ne hne] using congrFun
        ((mem_filter.mp (mem_coe.mp h₁)).2.trans (mem_filter.mp (mem_coe.mp h₂)).2.symm) j

private lemma sliceAt_card_le {n d r : ℕ} (i : Fin d) (P : Fin d → Finset (Fin n))
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : ∀ S ∈ ℱ, ∀ j, #(S j) = r) :
    #(sliceAt i P ℱ) ≤ #(colexSpace n r) := card_le_colexSpace fun _ hA ↦
  let ⟨S, hS, hSA⟩ := mem_image.mp (mem_coe.mp hA); hSA ▸ hℱ S (mem_filter.mp hS).1 i

private lemma card_compressCoord {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : ∀ S ∈ ℱ, ∀ j, #(S j) = r) :
    #(compressCoord r i ℱ) = #ℱ := by
  rw [compressCoord, card_biUnion]
  · rw [sum_congr rfl fun P _ ↦ by
      rw [card_image_of_injective _ fun _ _ h ↦ by simpa using congrFun h i,
        card_initSegFin (sliceAt_card_le i P hℱ), card_sliceAt_eq]]
    exact (card_eq_sum_card_fiberwise fun S hS ↦ mem_image_of_mem _ hS).symm
  · intro P₁ hP₁ P₂ hP₂ hne; simp only [Function.onFun, Finset.disjoint_left]; rintro _ hS₁ hS₂
    obtain ⟨A₁, -, rfl⟩ := mem_image.mp hS₁; obtain ⟨A₂, -, heq⟩ := mem_image.mp hS₂
    obtain ⟨S₁, -, rfl⟩ := mem_image.mp hP₁; obtain ⟨S₂, -, rfl⟩ := mem_image.mp hP₂
    exact hne ((projCoord_update_self (Function.update_self i ∅ S₁) A₁).symm.trans
      (heq ▸ projCoord_update_self (Function.update_self i ∅ S₂) A₂))

private lemma isCoordCompressed_compressCoord_self {n d r : ℕ} (i : Fin d)
    (ℱ : Finset (Fin d → Finset (Fin n))) : IsCoordCompressed r (compressCoord r i ℱ) i := by
  intro S hS B hlt hBr; obtain ⟨hP, hSi⟩ := mem_compressCoord.mp hS
  have hp : projCoord i (Function.update S i B) = projCoord i S := by
    simp [projCoord, Function.update_idem]
  refine mem_compressCoord.mpr ⟨hp ▸ hP, ?_⟩
  rw [Function.update_self, hp]; exact (initSegFin_isInitSeg n r _).2 hSi ⟨hlt, hBr⟩

private lemma isCoordCompressed_compressCoord_ne {n d r : ℕ} {i j : Fin d} (hji : j ≠ i)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hj : IsCoordCompressed r ℱ j) :
    IsCoordCompressed r (compressCoord r i ℱ) j := by
  intro S hS B hlt hBr; obtain ⟨hP, hSi⟩ := mem_compressCoord.mp hS
  let P := projCoord i S; let Q := Function.update P j B
  have hQ : projCoord i (Function.update S j B) = Q := Function.update_comm hji _ _ _
  have hsub : sliceAt i P ℱ ⊆ sliceAt i Q ℱ := fun _ hA ↦ by
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hA; obtain ⟨hTℱ, hTP⟩ := mem_filter.mp hT
    have hTj : T j = S j := by
      simpa [P, projCoord, Function.update_of_ne hji] using congrFun hTP j
    exact mem_image.mpr ⟨Function.update T j B, mem_filter.mpr ⟨hj T hTℱ B (hTj ▸ hlt) hBr,
      by rw [projCoord, Function.update_comm hji, ← projCoord, hTP]⟩,
      Function.update_of_ne hji.symm B T⟩
  obtain ⟨S₀, hS₀, hS₀P⟩ := mem_image.mp hP
  obtain ⟨T₀, hT₀, -⟩ := mem_image.mp (hsub (mem_image.mpr ⟨S₀, mem_filter.mpr ⟨hS₀, hS₀P⟩, rfl⟩))
  rw [mem_compressCoord, Function.update_of_ne hji.symm, hQ]
  exact ⟨mem_image.mpr ⟨T₀, (mem_filter.mp hT₀).1, (mem_filter.mp hT₀).2⟩,
    initSegFin_mono (card_le_card hsub) hSi⟩

private lemma sliceAt_prodShadow {n d : ℕ} (i : Fin d) {R : Fin d → Finset (Fin n)}
    (hRi : R i = ∅) (𝒢 : Finset (Fin d → Finset (Fin n))) :
    sliceAt i R (prodShadow 𝒢) =
      ∂ (((𝒢.image (projCoord i)).filter fun P ↦ ∀ k ≠ i, R k ∈ ∂ {P k}).biUnion
        fun P ↦ sliceAt i P 𝒢) := by
  ext B; rw [sliceAt, mem_image, mem_shadow_iff_singleton]; constructor
  · rintro ⟨T, hT, rfl⟩; obtain ⟨hTsh, hTR⟩ := mem_filter.mp hT
    obtain ⟨S, hS, hTS⟩ := mem_prodShadow.mp hTsh
    refine ⟨S i, mem_biUnion.mpr ⟨projCoord i S, mem_filter.mpr ⟨mem_image_of_mem _ hS,
      fun k hk ↦ ?_⟩, mem_image.mpr ⟨S, mem_filter.mpr ⟨hS, rfl⟩, rfl⟩⟩, hTS i⟩
    have hTk : T k = R k := by simpa [projCoord, Function.update_of_ne hk] using congrFun hTR k
    simpa [projCoord, Function.update_of_ne hk, hTk] using hTS k
  · rintro ⟨_, hA, hBA⟩; obtain ⟨P, hP, hAP⟩ := mem_biUnion.mp hA
    obtain ⟨-, hPR⟩ := mem_filter.mp hP; obtain ⟨S, hS, rfl⟩ := mem_image.mp hAP
    obtain ⟨hS𝒢, hSP⟩ := mem_filter.mp hS
    refine ⟨Function.update R i B, mem_filter.mpr ⟨mem_prodShadow.mpr ⟨S, hS𝒢, fun k ↦ ?_⟩,
      projCoord_update_self hRi B⟩, Function.update_self i B R⟩
    rcases eq_or_ne k i with rfl | hk
    · simpa [Function.update_self] using hBA
    · exact (by simpa [projCoord, Function.update_of_ne hk] using
        (congrFun hSP k).symm : P k = S k) ▸ by rw [Function.update_of_ne hk]; exact hPR k hk

private lemma card_prodShadow_compressCoord_le {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : ∀ S ∈ ℱ, ∀ j, #(S j) = r) :
    #(prodShadow (compressCoord r i ℱ)) ≤ #(prodShadow ℱ) := by
  let ℱ' := compressCoord r i ℱ; let 𝒰 := (prodShadow ℱ').image (projCoord i)
  have h1 : #(prodShadow ℱ') = ∑ R ∈ 𝒰, #(sliceAt i R (prodShadow ℱ')) := by
    rw [card_eq_sum_card_fiberwise (f := projCoord i) fun _ hT ↦ mem_image_of_mem _ hT,
      sum_congr rfl fun R _ ↦ (card_sliceAt_eq i R (prodShadow ℱ')).symm]
  have h2 : ∑ R ∈ 𝒰, #(sliceAt i R (prodShadow ℱ)) ≤ #(prodShadow ℱ) := by
    rw [sum_congr rfl fun R _ ↦ card_sliceAt_eq i R (prodShadow ℱ),
      ← card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)]
    exact card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)
  rw [h1]; refine (sum_le_sum fun R hR ↦ ?_).trans h2
  obtain ⟨T₀, -, rfl⟩ := mem_image.mp hR
  have hRi : projCoord i T₀ i = ∅ := Function.update_self i ∅ T₀
  rw [sliceAt_prodShadow i hRi ℱ', sliceAt_prodShadow i hRi ℱ]
  let M' := (ℱ'.image (projCoord i)).filter fun P ↦ ∀ k ≠ i, projCoord i T₀ k ∈ ∂ {P k}
  by_cases hM' : M'.Nonempty
  · have hM'_sub : M' ⊆ (ℱ.image (projCoord i)).filter
        fun P ↦ ∀ k ≠ i, projCoord i T₀ k ∈ ∂ {P k} := fun P hP ↦ by
      obtain ⟨hPimg, hPR⟩ := mem_filter.mp hP; obtain ⟨S', hS', rfl⟩ := mem_image.mp hPimg
      exact mem_filter.mpr ⟨(mem_compressCoord.mp hS').1, hPR⟩
    obtain ⟨P₀, hP₀, hmax⟩ := exists_max_image M' (fun P ↦ #(sliceAt i P ℱ)) hM'
    have hslice_eq (P : Fin d → Finset (Fin n)) (hPF : P ∈ ℱ.image (projCoord i)) :
        sliceAt i P ℱ' = initSegFin n r #(sliceAt i P ℱ) := by
      ext A; rw [sliceAt, mem_image]; constructor
      · rintro ⟨S, hS, rfl⟩
        exact (mem_filter.mp hS).2 ▸ (mem_compressCoord.mp (mem_filter.mp hS).1).2
      · intro hA; obtain ⟨S₀, _, hS₀P⟩ := mem_image.mp hPF
        have hp := projCoord_update_self (show P i = ∅ from hS₀P ▸ Function.update_self i ∅ S₀) A
        exact ⟨Function.update P i A, mem_filter.mpr ⟨mem_compressCoord.mpr
          (by rw [hp, Function.update_self]; exact ⟨hPF, hA⟩), hp⟩, Function.update_self i A P⟩
    rw [show (M'.biUnion fun P ↦ sliceAt i P ℱ') = initSegFin n r #(sliceAt i P₀ ℱ) from
      Subset.antisymm (biUnion_subset.mpr fun P hP ↦ by
        rw [hslice_eq P (mem_filter.mp (hM'_sub hP)).1]; exact initSegFin_mono (hmax P hP))
        (by rw [← hslice_eq P₀ (mem_filter.mp (hM'_sub hP₀)).1]
            exact subset_biUnion_of_mem (fun P ↦ sliceAt i P ℱ') hP₀)]
    refine (kruskal_katona (fun _ hA ↦ by
      obtain ⟨_, -, hAP⟩ := mem_biUnion.mp (mem_coe.mp hA)
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hAP; exact hℱ S (mem_filter.mp hS).1 i) ?_
      (initSegFin_isInitSeg n r #(sliceAt i P₀ ℱ)))
    rw [card_initSegFin (sliceAt_card_le i P₀ hℱ)]
    exact card_le_card (subset_biUnion_of_mem (fun P ↦ sliceAt i P ℱ) (hM'_sub hP₀))
  · rw [not_nonempty_iff_eq_empty] at hM'; simp only [M'] at hM'
    rw [hM', biUnion_empty, shadow_empty, card_empty]; exact Nat.zero_le _

private def compressPrefix {n d : ℕ} (r : ℕ) :
    (m : ℕ) → m ≤ d → Finset (Fin d → Finset (Fin n)) → Finset (Fin d → Finset (Fin n))
  | 0, _, ℱ => ℱ
  | m + 1, hm, ℱ => compressCoord r ⟨m, hm⟩ (compressPrefix r m (Nat.le_of_succ_le hm) ℱ)

private lemma compressPrefix_spec {n d : ℕ} (r m : ℕ) (hm : m ≤ d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : ∀ S ∈ ℱ, ∀ j, #(S j) = r) :
    (∀ S ∈ compressPrefix r m hm ℱ, ∀ j, #(S j) = r) ∧ #(compressPrefix r m hm ℱ) = #ℱ ∧
    #(prodShadow (compressPrefix r m hm ℱ)) ≤ #(prodShadow ℱ) ∧
    ∀ j : Fin d, (j : ℕ) < m → IsCoordCompressed r (compressPrefix r m hm ℱ) j := by
  induction m with
  | zero => exact ⟨hℱ, rfl, le_rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨hsz, hc, hsh, hcomp⟩ := ih (Nat.le_of_succ_le hm); let i : Fin d := ⟨m, hm⟩
    refine ⟨sized_compressCoord i hsz, (card_compressCoord i hsz).trans hc,
      (card_prodShadow_compressCoord_le i hsz).trans hsh, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjm | hlt
    · exact (Fin.ext hjm : j = i) ▸ isCoordCompressed_compressCoord_self i _
    · exact isCoordCompressed_compressCoord_ne (fun h ↦ by subst h; simp at hlt) (hcomp j hlt)

private def idxOfTotal (n r : ℕ) (A : Finset (Fin n)) : ℕ :=
  if h : #A = r then (idxOf n r h : ℕ) else 0

private lemma idxOfTotal_eq {n r : ℕ} {A : Finset (Fin n)} (hA : #A = r) :
    idxOfTotal n r A = (idxOf n r hA : ℕ) := by simp [idxOfTotal, hA]

private lemma idxOfTotal_inj {n r : ℕ} {A B : Finset (Fin n)} (hA : #A = r) (hB : #B = r)
    (h : idxOfTotal n r A = idxOfTotal n r B) : A = B := by
  rw [idxOfTotal_eq hA, idxOfTotal_eq hB] at h
  rw [← setAt_idxOf hA, ← setAt_idxOf hB, show idxOf n r hA = idxOf n r hB from Fin.ext h]

private def sFun (n r y : ℕ) : ℕ := #(∂ (initSegFin n r y))

private lemma sFun_zero (n r : ℕ) : sFun n r 0 = 0 := by
  simp [sFun, show initSegFin n r 0 = ∅ from eq_empty_iff_forall_notMem.mpr fun _ h ↦
    Nat.not_lt_zero _ (mem_initSegFin_iff.mp h).2]

private lemma sFun_mono (n r : ℕ) : Monotone (sFun n r) := fun _ _ h ↦
  card_le_card (shadow_mono (initSegFin_mono h))

private lemma psi_le_sFun {n r : ℕ} (hr : 1 ≤ r) {y : ℕ} (hy : y ≤ #(colexSpace n r)) :
    psi r hr (y : ℝ) ≤ (sFun n r y : ℝ) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy1
  · simp [psi_zero hr]
  · obtain ⟨x, hx, hxy⟩ := chooseReal_surjOn hr (by exact_mod_cast hy1 : (1 : ℝ) ≤ y)
    dsimp only at hxy
    have hkk := kruskal_katona_real hr hx (initSegFin_isInitSeg n r y).1
      (by rw [card_initSegFin hy]; exact hxy.le)
    rwa [← psi_choose hr hx, hxy] at hkk

private def shadowDown (s : ℕ → ℕ) {k : ℕ} (D : Finset (Fin k → ℕ)) : Finset (Fin k → ℕ) :=
  D.biUnion fun z ↦ Fintype.piFinset fun i ↦ range (s (z i + 1))

private lemma mem_shadowDown {s : ℕ → ℕ} {k : ℕ} {D : Finset (Fin k → ℕ)} {w : Fin k → ℕ} :
    w ∈ shadowDown s D ↔ ∃ z ∈ D, ∀ i, w i < s (z i + 1) := by
  simp [shadowDown, Fintype.mem_piFinset]

private lemma downset_of_compressed {n d r : ℕ} {ℱ : Finset (Fin d → Finset (Fin n))}
    (hℱ : ∀ S ∈ ℱ, ∀ j, #(S j) = r) (hcomp : ∀ j : Fin d, IsCoordCompressed r ℱ j)
    {D : Finset (Fin d → ℕ)} (hD : D = ℱ.image fun S i ↦ idxOfTotal n r (S i)) :
    #D = #ℱ ∧ (∀ z ∈ D, ∀ i, z i < #(colexSpace n r)) ∧
      ∀ z ∈ D, ∀ w : Fin d → ℕ, (∀ i, w i ≤ z i) → w ∈ D := by
  subst hD
  refine ⟨card_image_of_injOn fun S₁ h₁ S₂ h₂ heq ↦ funext fun i ↦
    idxOfTotal_inj (hℱ S₁ (mem_coe.mp h₁) i) (hℱ S₂ (mem_coe.mp h₂) i) (congrFun heq i),
    fun z hz i ↦ let ⟨S, hS, hSz⟩ := mem_image.mp hz; hSz ▸ by
      dsimp only; rw [idxOfTotal_eq (hℱ S hS i)]; exact (idxOf n r (hℱ S hS i)).isLt,
    fun z hz w hw ↦ ?_⟩
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hz
  have hbnd (i : Fin d) : w i < #(colexSpace n r) := (hw i).trans_lt <| by
    dsimp only; rw [idxOfTotal_eq (hℱ S hS i)]; exact (idxOf n r (hℱ S hS i)).isLt
  let T : Fin d → Finset (Fin n) := fun i ↦ setAt n r ⟨w i, hbnd i⟩
  have hpref : ∀ m ≤ d, (fun i : Fin d ↦ if (i : ℕ) < m then T i else S i) ∈ ℱ := by
    intro m; induction m with
    | zero => intro _; simpa using hS
    | succ m ih =>
      intro hm; let U : Fin d → Finset (Fin n) := fun i ↦ if (i : ℕ) < m then T i else S i
      have hU := ih (Nat.le_of_succ_le hm); let j : Fin d := ⟨m, hm⟩
      have hUj : U j = S j := ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl m)
      have hwj : w j ≤ (idxOf n r (hℱ S hS j) : ℕ) := by
        simpa [idxOfTotal_eq (hℱ S hS j)] using hw j
      have hU' : Function.update U j (T j) ∈ ℱ := by
        rcases eq_or_lt_of_le hwj with heq | hlt
        · rwa [show T j = U j from hUj ▸ (congrArg (setAt n r) (Fin.ext heq)).trans
            (setAt_idxOf _), Function.update_eq_self]
        · refine hcomp j U hU (T j) ?_ (setAt_card _)
          rw [hUj, ← idxOf_lt_iff (setAt_card ⟨w j, hbnd j⟩) (hℱ S hS j), idxOf_setAt]
          exact Fin.lt_def.mpr hlt
      convert hU' using 1; ext i a; rcases eq_or_ne i j with rfl | hne
      · simp [Function.update_self, j]
      · have : (i : ℕ) ≠ m := fun h ↦ hne (Fin.ext h)
        simp [Function.update_of_ne hne, U, show ((i : ℕ) < m + 1) ↔ ((i : ℕ) < m) by omega]
  exact mem_image.mpr ⟨T, by simpa using hpref d le_rfl,
    funext fun i ↦ by dsimp only [T]; rw [idxOfTotal_eq (setAt_card _), idxOf_setAt]⟩

private lemma card_prodShadow_eq_shadowDown {n d r : ℕ}
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : ∀ S ∈ ℱ, ∀ j, #(S j) = r)
    (hdown : ∀ z ∈ ℱ.image (fun S i ↦ idxOfTotal n r (S i)), ∀ w : Fin d → ℕ,
      (∀ i, w i ≤ z i) → w ∈ ℱ.image (fun S i ↦ idxOfTotal n r (S i))) :
    #(prodShadow ℱ) = #(shadowDown (sFun n r) (ℱ.image fun S i ↦ idxOfTotal n r (S i))) := by
  have hsh (y : ℕ) : ∂ (initSegFin n r y) = initSegFin n (r - 1) (sFun n r y) :=
    eq_initSegFin_of_isInitSeg (initSegFin_isInitSeg n r y).shadow
  have hs_le (y : ℕ) : sFun n r y ≤ #(colexSpace n (r - 1)) := by
    rw [sFun, hsh y]; exact card_le_colexSpace (initSegFin_isInitSeg n (r - 1) _).1
  refine card_nbij (fun T i ↦ idxOfTotal n (r - 1) (T i)) (fun T hT ↦ ?_)
      (fun T₁ hT₁ T₂ hT₂ h ↦ funext fun i ↦ idxOfTotal_inj (sized_prodShadow hℱ T₁
        (mem_coe.mp hT₁) i) (sized_prodShadow hℱ T₂ (mem_coe.mp hT₂) i) (congrFun h i))
      fun w hw ↦ ?_
  · obtain ⟨S, hS, hTS⟩ := mem_prodShadow.mp (mem_coe.mp hT)
    refine mem_coe.mpr (mem_shadowDown.mpr
      ⟨fun i ↦ idxOfTotal n r (S i), mem_image_of_mem _ hS, fun i ↦ ?_⟩)
    have hSi : S i ∈ initSegFin n r (idxOfTotal n r (S i) + 1) :=
      mem_initSegFin_iff.mpr ⟨hℱ S hS i, by rw [idxOfTotal_eq (hℱ S hS i)]; omega⟩
    have hTi := shadow_mono (singleton_subset_iff.mpr hSi) (hTS i)
    rw [hsh] at hTi; obtain ⟨hTr, _⟩ := mem_initSegFin_iff.mp hTi
    dsimp only; rwa [idxOfTotal_eq hTr]
  · obtain ⟨z, hz, hwz⟩ := mem_shadowDown.mp (mem_coe.mp hw)
    let T : Fin d → Finset (Fin n) := fun i ↦ setAt n (r - 1) ⟨w i, (hwz i).trans_le (hs_le _)⟩
    have hTi_mem (i : Fin d) : ∃ A ∈ initSegFin n r (z i + 1), T i ∈ ∂ {A} := by
      have hm : T i ∈ initSegFin n (r - 1) (sFun n r (z i + 1)) :=
        mem_initSegFin_iff.mpr ⟨setAt_card _, by rw [idxOf_setAt]; exact hwz i⟩
      rwa [← hsh, mem_shadow_iff_singleton] at hm
    choose A hA hTA using hTi_mem
    obtain ⟨S, hS, hSw'⟩ := mem_image.mp (hdown z hz (fun i ↦ idxOfTotal n r (A i)) fun i ↦ by
      obtain ⟨hAr, _⟩ := mem_initSegFin_iff.mp (hA i); rw [idxOfTotal_eq hAr]; omega)
    exact ⟨T, mem_coe.mpr (mem_prodShadow.mpr ⟨S, hS, fun i ↦ (idxOfTotal_inj (hℱ S hS i)
        (mem_initSegFin_iff.mp (hA i)).1 (congrFun hSw' i)) ▸ hTA i⟩),
      funext fun i ↦ by dsimp only [T]; rw [idxOfTotal_eq (setAt_card _), idxOf_setAt]⟩

private lemma sum_diff_mul_eq {m : ℕ} (f a : ℕ → ℝ) (hf0 : f 0 = 0) (ham : a m = 0) :
    ∑ y ∈ range m, (f (y + 1) - f y) * a y = ∑ y ∈ range m, f (y + 1) * (a y - a (y + 1)) := by
  have h1 := sum_range_succ (fun y ↦ f y * a y) m
  have h2 := sum_range_succ' (fun y ↦ f y * a y) m
  rw [hf0, zero_mul, add_zero] at h2; rw [ham, mul_zero, add_zero] at h1
  simp_rw [sub_mul, mul_sub, sum_sub_distrib]; linarith

private lemma sum_if_le_sub {m : ℕ} (a : ℕ → ℝ) :
    ∀ {y : ℕ}, y ≤ m → ∑ j ∈ range m, (if y ≤ j then a j - a (j + 1) else 0) = a y - a m := by
  induction m with
  | zero => intro y hy; obtain rfl := Nat.le_zero.mp hy; simp
  | succ m ih =>
    intro y hy; rw [sum_range_succ]
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp only [Nat.not_le.mpr (Nat.lt_succ_self m), ite_false, add_zero, sub_self]
      exact sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (mem_range.mp hj) (by omega)
    · have hym : y ≤ m := Nat.lt_succ_iff.mp hlt
      rw [ih hym, ite_eq_left_iff.mpr fun h ↦ absurd hym h]; ring

private lemma shadowDown_card_ge {r N : ℕ} (hr2 : 2 ≤ r) {s : ℕ → ℕ} (hs0 : s 0 = 0)
    (hs_mono : Monotone s) (hs_lb : ∀ y ≤ N, psi r (by omega) (y : ℝ) ≤ (s y : ℝ)) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {D : Finset (Fin k → ℕ)}, D.Nonempty →
      (∀ z ∈ D, ∀ i, z i < N) → (∀ z ∈ D, ∀ w : Fin k → ℕ, (∀ i, w i ≤ z i) → w ∈ D) →
        psiK r (by omega) k (#D) ≤ (#(shadowDown s D) : ℝ)
  | 0, hk, _, _, _, _ => absurd hk (by omega)
  | 1, _, D, hne, hbnd, hdown => by
    obtain ⟨z₀, hz₀, hz₀M⟩ := mem_image.mp (max'_mem _ (hne.image (· 0)))
    let M : ℕ := (D.image (· 0)).max' (hne.image _)
    have hz_le {z : Fin 1 → ℕ} (hz : z ∈ D) : z 0 ≤ M :=
      le_max' _ (z 0) (mem_image_of_mem (· 0) hz)
    have hDc : #D = M + 1 := (card_nbij (fun z : Fin 1 → ℕ ↦ z 0)
      (fun _ hz ↦ mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (hz_le (mem_coe.mp hz)))))
      (fun _ _ _ _ h ↦ funext fun i ↦ Fin.eq_zero i ▸ h)
      fun y hy ↦ ⟨fun _ ↦ y, mem_coe.mpr (hdown z₀ hz₀ _ fun i ↦ by
        rw [Fin.eq_zero i, hz₀M]; exact Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hy))),
        rfl⟩).trans (card_range _)
    have hSc : #(shadowDown s D) = s (M + 1) := (card_nbij (fun w : Fin 1 → ℕ ↦ w 0)
      (fun _ hw ↦ let ⟨_, hz, hwz⟩ := mem_shadowDown.mp (mem_coe.mp hw); mem_coe.mpr
        (mem_range.mpr ((hwz 0).trans_le (hs_mono (Nat.succ_le_succ (hz_le hz))))))
      (fun _ _ _ _ h ↦ funext fun i ↦ Fin.eq_zero i ▸ h)
      fun a ha ↦ ⟨fun _ ↦ a, mem_coe.mpr (mem_shadowDown.mpr ⟨z₀, hz₀, fun i ↦ by
        rw [Fin.eq_zero i, hz₀M]; exact mem_range.mp (mem_coe.mp ha)⟩), rfl⟩).trans
      (card_range _)
    rw [psiK_one (by omega), hDc, hSc]; exact hs_lb (M + 1) (by have := hbnd z₀ hz₀ 0; omega)
  | k + 2, _, D, hne, hbnd, hdown => by
    have hk : 1 ≤ k + 1 := Nat.le_add_left 1 k; have hr : 1 ≤ r := by omega
    obtain ⟨z₀, hz₀, hz₀M⟩ := mem_image.mp (max'_mem _ (hne.image fun w : Fin (k + 2) → ℕ ↦ w 0))
    let m : ℕ := (D.image fun z : Fin (k + 2) → ℕ ↦ z 0).max' (hne.image _) + 1
    have hz_lt_m {z : Fin (k + 2) → ℕ} (hz : z ∈ D) : z 0 < m :=
      Nat.lt_succ_of_le (le_max' _ (z 0) (mem_image_of_mem (fun w : Fin (k + 2) → ℕ ↦ w 0) hz))
    have hmN : m ≤ N := by have := hbnd z₀ hz₀ 0; dsimp only [m]; omega
    let Dy (y : ℕ) : Finset (Fin (k + 1) → ℕ) := (D.filter fun z ↦ z 0 = y).image Fin.tail
    have hmem_Dy {y : ℕ} {w : Fin (k + 1) → ℕ} : w ∈ Dy y ↔ Fin.cons y w ∈ D :=
      ⟨fun hw ↦ let ⟨z, hz, hzw⟩ := mem_image.mp hw
        (mem_filter.mp hz).2 ▸ hzw ▸ (Fin.cons_self_tail z).symm ▸ (mem_filter.mp hz).1,
        fun hc ↦ mem_image.mpr ⟨Fin.cons y w, mem_filter.mpr ⟨hc, rfl⟩, by simp⟩⟩
    have hDy_ne : ∀ y ∈ range m, (Dy y).Nonempty := fun y hy ↦ ⟨Fin.tail z₀, hmem_Dy.mpr
      (hdown z₀ hz₀ _ (Fin.cases (by
        simp only [Fin.cons_zero, hz₀M]; dsimp only [m] at *; have := mem_range.mp hy; omega)
        fun _ ↦ le_rfl))⟩
    have hDy_anti {y₁ y₂ : ℕ} (hle : y₁ ≤ y₂) : Dy y₂ ⊆ Dy y₁ := fun _ hw ↦
      hmem_Dy.mpr (hdown _ (hmem_Dy.mp hw) _ (Fin.cases hle fun _ ↦ le_rfl))
    have hDy_empty : Dy m = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      have := le_max' _ _ (mem_image_of_mem (fun z : Fin (k + 2) → ℕ ↦ z 0) (hmem_Dy.mp hw))
      simp only [Fin.cons_zero] at this; dsimp only [m] at this; omega
    have hcard_D : #D = ∑ y ∈ range m, #(Dy y) := by
      rw [card_eq_sum_card_fiberwise (f := fun z : Fin (k + 2) → ℕ ↦ z 0) (t := range m)
        fun z hz ↦ mem_range.mpr (hz_lt_m hz)]
      exact sum_congr rfl fun y _ ↦ (card_image_of_injOn fun z₁ h₁ z₂ h₂ h ↦ by
        rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂,
          (mem_filter.mp (mem_coe.mp h₁)).2, (mem_filter.mp (mem_coe.mp h₂)).2, h]).symm
    let piece (y : ℕ) : Finset (Fin (k + 2) → ℕ) :=
      (Ico (s y) (s (y + 1)) ×ˢ shadowDown s (Dy y)).image fun p ↦ Fin.cons p.1 p.2
    have hsh_eq : shadowDown s D = (range m).biUnion piece := by
      ext w; rw [mem_biUnion]; constructor
      · intro hw; obtain ⟨z, hzD, hwz⟩ := mem_shadowDown.mp hw
        let P : ℕ → Prop := fun y ↦ w 0 < s (y + 1); have hEx : ∃ y, P y := ⟨z 0, hwz 0⟩
        let y₀ := Nat.find hEx
        have hsy₀ : s y₀ ≤ w 0 := y₀.eq_zero_or_pos.elim (fun h ↦ by simp [h, hs0]) fun h ↦ by
          have hm := Nat.find_min hEx (Nat.sub_lt h one_pos)
          change ¬ w 0 < s ((y₀ - 1) + 1) at hm; rwa [Nat.sub_add_cancel h, not_lt] at hm
        exact ⟨y₀, mem_range.mpr ((Nat.find_min' hEx (hwz 0)).trans_lt (hz_lt_m hzD)),
          mem_image.mpr ⟨(w 0, Fin.tail w),
            mem_product.mpr ⟨mem_Ico.mpr ⟨hsy₀, Nat.find_spec hEx⟩,
              mem_shadowDown.mpr ⟨Fin.tail z, hDy_anti (Nat.find_min' hEx (hwz 0))
                (hmem_Dy.mpr (by rwa [Fin.cons_self_tail])), fun i ↦ hwz i.succ⟩⟩,
            Fin.cons_self_tail w⟩⟩
      · rintro ⟨y, -, hw⟩; obtain ⟨⟨a, v⟩, hp, rfl⟩ := mem_image.mp hw
        obtain ⟨ha, hv⟩ := mem_product.mp hp; obtain ⟨z', hz', hvz'⟩ := mem_shadowDown.mp hv
        exact mem_shadowDown.mpr ⟨Fin.cons y z', hmem_Dy.mp hz',
          Fin.cases (mem_Ico.mp ha).2 fun i ↦ by simpa using hvz' i⟩
    have hdisj : (range m : Set ℕ).PairwiseDisjoint piece := fun y₁ _ y₂ _ hne ↦
      Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
        obtain ⟨⟨a₁, _⟩, hp₁, rfl⟩ := mem_image.mp hw₁
        obtain ⟨⟨a₂, _⟩, hp₂, heq⟩ := mem_image.mp hw₂
        have ha1 := mem_Ico.mp (mem_product.mp hp₁).1
        have ha2 := mem_Ico.mp (mem_product.mp hp₂).1
        have haeq : a₁ = a₂ := by simpa using (congrFun heq 0).symm
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hs_mono (show y₁ + 1 ≤ y₂ by omega); omega
        · have := hs_mono (show y₂ + 1 ≤ y₁ by omega); omega
    have hsh_card : #(shadowDown s D) =
        ∑ y ∈ range m, (s (y + 1) - s y) * #(shadowDown s (Dy y)) := by
      rw [hsh_eq, card_biUnion hdisj]; refine sum_congr rfl fun y _ ↦ ?_
      rw [card_image_of_injective _ (fun _ _ h ↦ Prod.ext (by simpa using congrFun h 0)
        (by simpa using congrArg Fin.tail h)), card_product, Nat.card_Ico]
    let u : ℕ → ℝ := fun y ↦ (#(Dy y) : ℝ); let U : ℝ := (#D : ℝ)
    have hU_eq : ∑ y ∈ range m, u y = U := by dsimp [u, U]; exact_mod_cast hcard_D.symm
    have hU_ge : (m : ℝ) ≤ U := hU_eq ▸ by
      simpa using sum_le_sum (s := range m) fun y hy ↦
        (Nat.one_le_cast.mpr (hDy_ne y hy).card_pos : (1 : ℝ) ≤ u y)
    have hU_pos : 0 < U := lt_of_lt_of_le (by positivity : (0 : ℝ) < m) hU_ge
    let a : ℕ → ℝ := fun y ↦ psiK r hr (k + 1) (u y)
    have hstep1 : ∑ y ∈ range m, ((s (y + 1) : ℝ) - s y) * a y ≤ (#(shadowDown s D) : ℝ) := by
      rw [hsh_card, Nat.cast_sum]; refine sum_le_sum fun y hy ↦ ?_
      have hsy_le : s y ≤ s (y + 1) := hs_mono (Nat.le_succ y)
      rw [Nat.cast_mul, Nat.cast_sub hsy_le]
      exact mul_le_mul_of_nonneg_left (shadowDown_card_ge hr2 hs0 hs_mono hs_lb hk (hDy_ne y hy)
        (fun z hz i ↦ by simpa using hbnd (Fin.cons y z) (hmem_Dy.mp hz) i.succ)
        (fun z hz w hw ↦ hmem_Dy.mpr (hdown _ (hmem_Dy.mp hz) _ (Fin.cases le_rfl fun i ↦ by
          simpa using hw i)))) (sub_nonneg.mpr (by exact_mod_cast hsy_le))
    have ha_anti : Antitone a := fun _ _ hle ↦ (psiK_monotoneOn hr2 hk) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by dsimp only [u]; exact_mod_cast card_le_card (hDy_anti hle))
    have ham : a m = 0 := by simp [a, u, hDy_empty, psiK_zero hr hk]
    let dψ (y : ℕ) : ℝ := psi r hr ((y + 1 : ℕ) : ℝ) - psi r hr (y : ℝ)
    have hstep2 : ∑ y ∈ range m, dψ y * a y ≤ ∑ y ∈ range m, ((s (y + 1) : ℝ) - s y) * a y := by
      rw [sum_diff_mul_eq (fun y ↦ (s y : ℝ)) a (by simp [hs0]) ham,
        sum_diff_mul_eq (fun y ↦ psi r hr (y : ℝ)) a (by simp [psi_zero hr]) ham]
      exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right
        (hs_lb (y + 1) ((Nat.succ_le_of_lt (mem_range.mp hy)).trans hmN))
        (sub_nonneg.mpr (ha_anti (Nat.le_succ y)))
    let w : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * (u j - u (j + 1)) / U
    have hw_nn : ∀ j ∈ range m, 0 ≤ w j := fun j _ ↦ div_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (by dsimp [u]; exact_mod_cast card_le_card (hDy_anti (Nat.le_succ j)))))
      hU_pos.le
    have hum : u m = 0 := by simp [u, hDy_empty]
    have hw_sum : ∑ j ∈ range m, w j = 1 := by
      have hdiff1 : ∑ y ∈ range m, (((y + 1 : ℕ) : ℝ) - (y : ℝ)) * u y = U :=
        hU_eq ▸ sum_congr rfl fun y _ ↦ by push_cast; ring
      dsimp only [w]; simp_rw [div_eq_mul_inv]
      rw [← sum_mul, ← sum_diff_mul_eq (fun y : ℕ ↦ (y : ℝ)) u (by simp) hum, hdiff1,
        mul_inv_cancel₀ hU_pos.ne']
    let term (y j : ℕ) : ℝ :=
      w j * if y ≤ j then psiK r hr (k + 1) (U / ((j + 1 : ℕ) : ℝ)) else 0
    have hjensen : ∀ y ∈ range m, ∑ j ∈ range m, term y j ≤ a y := fun y hy ↦ by
      let p : ℕ → ℝ := fun j ↦ if y ≤ j then U / ((j + 1 : ℕ) : ℝ) else 0
      have hconc := (psiK_concaveOn hr2 hk).le_map_sum (p := p) hw_nn hw_sum fun j _ ↦ by
        dsimp only [p]; rw [Set.mem_Ici]; split_ifs <;> positivity
      have hwp : ∑ j ∈ range m, w j • p j = u y := by
        rw [sum_congr rfl fun j _ ↦ (by
          dsimp only [w, p, smul_eq_mul]; split_ifs
          · have : U ≠ 0 := hU_pos.ne'; field_simp
          · simp : w j • p j = if y ≤ j then u j - u (j + 1) else 0),
          sum_if_le_sub u (mem_range.mp hy).le, hum, sub_zero]
      rw [hwp] at hconc; exact (le_of_eq (sum_congr rfl fun j _ ↦ by
        dsimp only [term, p, smul_eq_mul]; split_ifs <;> simp [psiK_zero hr hk])).trans hconc
    have hstep3 : psiK r hr (k + 2) U ≤ ∑ y ∈ range m, dψ y * a y := by
      have hdψ_ite (j : ℕ) (hj : j < m) :
          (∑ y ∈ range m, if y ≤ j then dψ y else 0) = psi r hr ((j + 1 : ℕ) : ℝ) := by
        rw [← sum_filter, show (range m).filter (· ≤ j) = range (j + 1) from by
          ext y; simp only [mem_filter, mem_range]; omega]
        exact (sum_range_sub (fun y : ℕ ↦ psi r hr (y : ℝ)) (j + 1)).trans (by simp [psi_zero hr])
      calc psiK r hr (k + 2) U = ∑ j ∈ range m, w j * psiK r hr (k + 2) U := by
            rw [← sum_mul, hw_sum, one_mul]
        _ ≤ ∑ j ∈ range m, w j * (psi r hr ((j + 1 : ℕ) : ℝ) *
              psiK r hr (k + 1) (U / ((j + 1 : ℕ) : ℝ))) := sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (psi_mul_psiK_ge hr2 hk (by exact_mod_cast Nat.succ_pos j)
              ((by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj) :
                ((j + 1 : ℕ) : ℝ) ≤ m).trans hU_ge)) (hw_nn j hj)
        _ = ∑ j ∈ range m, ∑ y ∈ range m, dψ y * term y j := sum_congr rfl fun j hj ↦ by
            rw [← hdψ_ite j (mem_range.mp hj), mul_left_comm, sum_mul]
            exact sum_congr rfl fun y _ ↦ by dsimp only [term]; split_ifs <;> ring
        _ = ∑ y ∈ range m, dψ y * ∑ j ∈ range m, term y j := by
            rw [sum_comm]; exact sum_congr rfl fun y _ ↦ (mul_sum _ _ _).symm
        _ ≤ ∑ y ∈ range m, dψ y * a y := sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
            (hjensen y hy) (sub_nonneg.mpr ((psi_strictMonoOn hr2).monotoneOn
              (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ y)))
    exact hstep3.trans (hstep2.trans hstep1)

private lemma multidimensional_kruskal_katona_fin {n d r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : (r : ℝ) ≤ x) {ℱ : Finset (Fin d → Finset (Fin n))}
    (hℱ : ∀ S ∈ ℱ, ∀ i : Fin d, #(S i) = r) (hcard : (Ring.choose x r) ^ d ≤ (#ℱ : ℝ)) :
    (Ring.choose x (r - 1)) ^ d ≤ (#(prodShadow ℱ) : ℝ) := by
  have hx1 : (1 : ℝ) ≤ Ring.choose x r := ((chooseOrderIso r hr) ⟨x, hx⟩).property
  have hℱ_ne : ℱ.Nonempty :=
    card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (pow_pos (by linarith) d) hcard))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [prodShadow_zero, pow_zero]; exact_mod_cast hℱ_ne.card_pos
  · rcases eq_or_lt_of_le hr with rfl | hr2
    · obtain ⟨S, hS⟩ := hℱ_ne; simp only [Nat.sub_self, Ring.choose_zero_right, one_pow]
      refine Nat.one_le_cast.mpr
        (card_pos.mpr ⟨fun _ ↦ ∅, mem_prodShadow.mpr ⟨S, hS, fun i ↦ ?_⟩⟩)
      obtain ⟨a, ha⟩ := card_pos.mp (by rw [hℱ S hS i]; omega)
      simpa [card_eq_zero.mp (by rw [card_erase_of_mem ha, hℱ S hS i])] using
        erase_mem_shadow (mem_singleton_self (S i)) ha
    · obtain ⟨hsz, hc, hsh, hcomp⟩ := compressPrefix_spec r d le_rfl hℱ
      let D := (compressPrefix r d le_rfl ℱ).image fun S i ↦ idxOfTotal n r (S i)
      obtain ⟨hDcard, hDbnd, hDdown⟩ := downset_of_compressed hsz (fun j ↦ hcomp j j.isLt) rfl
      have hDne : D.Nonempty := by rw [← card_pos, hDcard, hc]; exact hℱ_ne.card_pos
      have hxD : Ring.choose x r ≤ (#D : ℝ) ^ (1 / (d : ℝ)) := by
        rw [show Ring.choose x r = ((Ring.choose x r) ^ d) ^ (1 / (d : ℝ)) from by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            mul_one_div_cancel (by positivity : (d : ℝ) ≠ 0), Real.rpow_one]]
        exact Real.rpow_le_rpow (pow_nonneg (by linarith) d)
          (by dsimp only [D]; rw [hDcard, hc]; exact hcard) (by positivity)
      have hpsi_le : Ring.choose x (r - 1) ≤ psi r hr ((#D : ℝ) ^ (1 / (d : ℝ))) :=
        (psi_choose hr hx) ▸ (psi_strictMonoOn hr2).monotoneOn (Set.mem_Ici.mpr (by linarith))
          (Set.mem_Ici.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hxD
      exact (pow_le_pow_left₀ (chooseReal_nonneg
          ((Nat.cast_le.mpr (by omega : r - 1 - 1 ≤ r)).trans hx)) hpsi_le d).trans
        ((shadowDown_card_ge hr2 (sFun_zero n r) (sFun_mono n r) (fun _ hy ↦ psi_le_sFun hr hy)
          hd hDne hDbnd hDdown).trans
          (by exact_mod_cast ((card_prodShadow_eq_shadowDown hsz hDdown).symm.trans_le hsh)))

/-- **Bukh's Multidimensional Kruskal–Katona Theorem**: for `1 ≤ r ≤ x` and a finite family `ℱ`
of `d`-tuples of `r`-element subsets of `α`, if `(Ring.choose x r) ^ d ≤ (#ℱ : ℝ)`,
then `(Ring.choose x (r - 1)) ^ d ≤ (#(prodShadow ℱ) : ℝ)`. -/
theorem multidimensional_kruskal_katona {α : Type*} [DecidableEq α] {d r : ℕ}
    (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) ≤ x) {ℱ : Finset (Fin d → Finset α)}
    (hℱ : ∀ S ∈ ℱ, ∀ i : Fin d, #(S i) = r) (hcard : (Ring.choose x r) ^ d ≤ (#ℱ : ℝ)) :
    (Ring.choose x (r - 1)) ^ d ≤ (#(prodShadow ℱ) : ℝ) := by
  let U : Finset α := ℱ.biUnion fun S ↦ univ.biUnion S; let e := Fintype.equivFin ↥U
  let f : Fin (Fintype.card ↥U) ↪ α :=
    ⟨fun k ↦ (e.symm k).val, Subtype.val_injective.comp e.symm.injective⟩
  let pre (S : Fin d → Finset α) (i : Fin d) := ((S i).subtype (· ∈ U)).map e.toEmbedding
  have hsub_U {S : Fin d → Finset α} (hS : S ∈ ℱ) (i : Fin d) : S i ⊆ U :=
    (subset_biUnion_of_mem S (mem_univ i)).trans
      (subset_biUnion_of_mem (fun S ↦ univ.biUnion S) hS)
  have hinj_pre : (ℱ : Set (Fin d → Finset α)).InjOn pre := fun S₁ h₁ S₂ h₂ h ↦ funext fun i ↦ by
    rw [← pre_map_eq U e (hsub_U (mem_coe.mp h₁) i), ← pre_map_eq U e (hsub_U (mem_coe.mp h₂) i)]
    exact congrArg (·.map f) (congrFun h i)
  have hres := multidimensional_kruskal_katona_fin hr hx (fun _ hS' i ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
    dsimp only [pre]; rw [← card_map f, pre_map_eq U e (hsub_U hS i)]; exact hℱ S hS i)
    ((card_image_of_injOn hinj_pre).symm ▸ hcard)
  let mapF (T' : Fin d → Finset (Fin (Fintype.card ↥U))) (i : Fin d) := (T' i).map f
  have hsub_sh : (prodShadow (ℱ.image pre)).image mapF ⊆ prodShadow ℱ := fun _ hT ↦ by
    obtain ⟨T', hT', rfl⟩ := mem_image.mp hT; obtain ⟨S', hS', hT'S'⟩ := mem_prodShadow.mp hT'
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
    exact mem_prodShadow.mpr ⟨S, hS, fun i ↦ (pre_map_eq U e (hsub_U hS i)) ▸
      (mem_shadow_singleton_emb f).mpr ⟨T' i, hT'S' i, rfl⟩⟩
  exact hres.trans (Nat.cast_le.mpr ((card_image_of_injective _ fun _ _ h ↦ funext fun i ↦
    map_injective f (congrFun h i)).symm.trans_le (card_le_card hsub_sh)))

/-- Equality-hypothesis form of `Finset.multidimensional_kruskal_katona`. -/
theorem multidimensional_kruskal_katona_eq {α : Type*} [DecidableEq α] {d r : ℕ}
    (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) ≤ x) {ℱ : Finset (Fin d → Finset α)}
    (hℱ : ∀ S ∈ ℱ, ∀ i : Fin d, #(S i) = r) (hcard : (#ℱ : ℝ) = (Ring.choose x r) ^ d) :
    (Ring.choose x (r - 1)) ^ d ≤ (#(prodShadow ℱ) : ℝ) :=
  multidimensional_kruskal_katona hr hx hℱ hcard.ge

/-- **Iterated Multidimensional Kruskal–Katona Theorem**: for `j ≤ r ≤ x` and a finite family `ℱ`
of `d`-tuples of `r`-element subsets of `α`, `(Ring.choose x r) ^ d ≤ (#ℱ : ℝ)` implies
`(Ring.choose x (r - j)) ^ d ≤ (#(prodShadow^[j] ℱ) : ℝ)`. -/
theorem multidimensional_kruskal_katona_iterate {α : Type*} [DecidableEq α]
    {d r j : ℕ} (hj : j ≤ r) {x : ℝ} (hx : (r : ℝ) ≤ x) {ℱ : Finset (Fin d → Finset α)}
    (hℱ : ∀ S ∈ ℱ, ∀ i : Fin d, #(S i) = r) (hcard : (Ring.choose x r) ^ d ≤ (#ℱ : ℝ)) :
    (Ring.choose x (r - j)) ^ d ≤ (#(prodShadow^[j] ℱ) : ℝ) := by
  induction j with
  | zero => simpa using hcard
  | succ m ih =>
    have hstep := multidimensional_kruskal_katona (by omega : 1 ≤ r - m)
      ((by exact_mod_cast Nat.sub_le r m : ((r - m : ℕ) : ℝ) ≤ (r : ℝ)).trans hx)
      (sized_prodShadow_iterate hℱ) (ih (Nat.le_of_succ_le hj))
    simpa [Function.iterate_succ_apply', Nat.sub_sub] using hstep

end MultidimensionalKruskalKatona

end Finset
