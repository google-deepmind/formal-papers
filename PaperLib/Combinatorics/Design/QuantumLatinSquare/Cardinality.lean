module

public import PaperLib.Combinatorics.Design.QuantumLatinSquare.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Quantum Latin Squares: Phase Equivalence and Cardinality

Criteria for global phase equivalence on complex normed and inner product spaces (via the unit
circle `Circle`, complex scalar multiples, orthogonality, and coordinate support and ratios),
general covering and separation bounds for quantum Latin square cardinality, and exact cardinality
rigidity in orders `1` and `2`.

## Main results

- `PaperLib.phaseEquiv_iff_exists_circle`, `PaperLib.phaseEquiv_iff_exists_smul`,
  `PaperLib.not_phaseEquiv_of_forall_smul_ne`, `PaperLib.not_phaseEquiv_of_inner_eq_zero`,
  `PaperLib.not_phaseEquiv_of_coord_ne_zero_eq_zero`, `PaperLib.not_phaseEquiv_of_two_coords`:
  characterizations and obstructions for global phase equivalence `PaperLib.PhaseEquiv`.
- `PaperLib.QuantumLatinSquare.card_le_of_forall_exists_phaseEquiv`,
  `PaperLib.QuantumLatinSquare.le_card_of_pairwise_not_phaseEquiv`,
  `PaperLib.QuantumLatinSquare.card_eq_of_list`: general covering upper bounds, separation
  lower bounds, and exact cardinality determination from pairwise phase-inequivalent
  representative families.
- `PaperLib.QuantumLatinSquare.card_eq_one_of_order_one`,
  `PaperLib.QuantumLatinSquare.card_eq_two_of_order_two`: exact cardinality rigidity for quantum
  Latin squares of orders `1` and `2`.

## References

- B. Musto and J. Vicary, *Quantum Latin squares and unitary error bases*,
  Quantum Inf. Comput. 16 (2016), no. 15–16, 1318–1332, doi:10.26421/qic16.15-16-4.
- D. Goyeneche, Z. Raissi, S. Di Martino, and K. Życzkowski,
  *Entanglement and quantum combinatorial designs*,
  Phys. Rev. A 97 (2018), 062326, doi:10.1103/physreva.97.062326.
- I. Nechita and J. Pillet, *SudoQ -- a quantum variant of the popular game*,
  Quantum Inf. Comput. 21 (2021), no. 9–10, doi:10.26421/qic21.9-10-4.
- J. Dénes and A. D. Keedwell, *Latin Squares and their Applications*, 2nd ed.,
  Academic Press, 2015, doi:10.1016/c2014-0-03412-0.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
  Cambridge University Press, 2012, doi:10.1017/cbo9781139020411.
* Zhipeng Xu, *Three Quantum Latin Squares of Order 6 with Cardinalities 13, 15, and 17*,
  arXiv:2605.15540 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Criteria and obstructions for global phase equivalence -/

section PhaseCriteria

/-- Two vectors in a complex normed space are globally phase-equivalent if and only if they differ
by multiplication by an element of the unit circle `Circle`. -/
theorem phaseEquiv_iff_exists_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : E} : PhaseEquiv u v ↔ ∃ z : Circle, (z : ℂ) • v = u := by
  rw [phaseEquiv_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨Circle.exp θ, by rw [Circle.coe_exp]⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ, by rw [Circle.coe_exp]⟩

/-- Two unit vectors in a complex normed space are globally phase-equivalent if and only if one is
a complex scalar multiple of the other. -/
theorem phaseEquiv_iff_exists_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : PhaseEquiv u v ↔ ∃ c : ℂ, c • v = u := by
  rw [phaseEquiv_iff_exists_circle]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz⟩, ?_⟩
  rintro ⟨c, rfl⟩
  have hc : ‖c‖ = 1 := by
    rw [norm_smul, hv, mul_one] at hu
    exact hu
  exact ⟨⟨c, by simp [Submonoid.unitSphere, hc]⟩, rfl⟩

/-- Two unit vectors in a complex normed space are not globally phase-equivalent if no complex
scalar multiple of the second equals the first. -/
theorem not_phaseEquiv_of_forall_smul_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ∀ c : ℂ, c • v ≠ u) :
    ¬ PhaseEquiv u v := by
  rw [phaseEquiv_iff_exists_smul hu hv]
  rintro ⟨c, hc⟩
  exact h c hc

/-- Two vectors in a complex inner product space are not globally phase-equivalent when the second
has unit norm and their inner product vanishes. -/
theorem not_phaseEquiv_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : E} (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0) :
    ¬ PhaseEquiv u v := by
  rw [phaseEquiv_iff]
  rintro ⟨θ, rfl⟩
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hv] at huv
  simp at huv

/-- Two vectors in `EuclideanSpace ℂ (Fin n)` are not globally phase-equivalent if one has a
nonzero coordinate where the other vanishes. -/
theorem not_phaseEquiv_of_coord_ne_zero_eq_zero {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)}
    {k : Fin n} (huk : u k ≠ 0) (hvk : v k = 0) : ¬ PhaseEquiv u v := by
  rw [phaseEquiv_iff]
  rintro ⟨θ, rfl⟩
  simp [hvk] at huk

/-- Two vectors in `EuclideanSpace ℂ (Fin n)` are not globally phase-equivalent if they exhibit
distinct nonzero coordinate ratios at two coordinates. -/
theorem not_phaseEquiv_of_two_coords {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)}
    {k₁ k₂ : Fin n} {c₁ c₂ : ℂ} (hu₁ : u k₁ = c₁ * v k₁) (hv₁ : v k₁ ≠ 0)
    (hu₂ : u k₂ = c₂ * v k₂) (hv₂ : v k₂ ≠ 0) (hc : c₁ ≠ c₂) : ¬ PhaseEquiv u v := by
  rw [phaseEquiv_iff]
  rintro ⟨θ, rfl⟩
  have hk₁ : Complex.exp ((θ : ℂ) * Complex.I) * v k₁ = c₁ * v k₁ := by
    simpa [PiLp.smul_apply] using hu₁
  have hk₂ : Complex.exp ((θ : ℂ) * Complex.I) * v k₂ = c₂ * v k₂ := by
    simpa [PiLp.smul_apply] using hu₂
  exact hc ((mul_right_cancel₀ hv₁ hk₁).symm.trans (mul_right_cancel₀ hv₂ hk₂))

end PhaseCriteria

/-! ### Cardinality bounds and order-one / order-two rigidity -/

namespace QuantumLatinSquare

/-- If every entry of a quantum Latin square `Φ` is globally phase-equivalent to some member of an
`m`-element family `v`, then `Φ.card ≤ m`. -/
theorem card_le_of_forall_exists_phaseEquiv {n m : ℕ} (Φ : QuantumLatinSquare n)
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (hcover : ∀ i j, ∃ a, PhaseEquiv (Φ i j) (v a)) :
    Φ.card ≤ m := by
  classical
  let qmk := Quotient.mk (phaseSetoid (EuclideanSpace ℂ (Fin n)))
  have hsub : Φ.phaseClasses ⊆ (Finset.univ : Finset (Fin m)).image (fun a ↦ qmk (v a)) := by
    intro q hq
    obtain ⟨i, j, rfl⟩ := (Φ.mem_phaseClasses_iff q).mp hq
    obtain ⟨a, ha⟩ := hcover i j
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (Quotient.sound ha).symm⟩
  calc
    Φ.card = Φ.phaseClasses.card := Φ.card_def
    _ ≤ ((Finset.univ : Finset (Fin m)).image (fun a ↦ qmk (v a))).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := Finset.card_fin m

/-- If `v` is an `m`-element family of pairwise globally phase-inequivalent vectors each
phase-equivalent to some entry of `Φ`, then `m ≤ Φ.card`. -/
theorem le_card_of_pairwise_not_phaseEquiv {n m : ℕ} (Φ : QuantumLatinSquare n)
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (hmem : ∀ a, ∃ i j, PhaseEquiv (Φ i j) (v a))
    (hpair : Pairwise fun a b ↦ ¬ PhaseEquiv (v a) (v b)) : m ≤ Φ.card := by
  classical
  let qmk := Quotient.mk (phaseSetoid (EuclideanSpace ℂ (Fin n)))
  have hinj : Function.Injective (fun a : Fin m ↦ qmk (v a)) := by
    intro a b hab
    by_contra hne
    exact hpair hne (Quotient.eq.mp hab)
  have hsub : (Finset.univ : Finset (Fin m)).image (fun a ↦ qmk (v a)) ⊆ Φ.phaseClasses := by
    intro q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨i, j, hij⟩ := hmem a
    exact (Φ.mem_phaseClasses_iff (qmk (v a))).mpr ⟨i, j, Quotient.sound hij⟩
  calc
    m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ = ((Finset.univ : Finset (Fin m)).image (fun a ↦ qmk (v a))).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ Φ.phaseClasses.card := Finset.card_le_card hsub
    _ = Φ.card := Φ.card_def.symm

/-- If an `m`-element family `v` of pairwise globally phase-inequivalent vectors covers every entry
of `Φ` up to global phase and each member appears in `Φ` up to global phase, then `Φ.card = m`. -/
theorem card_eq_of_list {n m : ℕ} (Φ : QuantumLatinSquare n)
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (hcover : ∀ i j, ∃ a, PhaseEquiv (Φ i j) (v a))
    (hmem : ∀ a, ∃ i j, PhaseEquiv (Φ i j) (v a))
    (hpair : Pairwise fun a b ↦ ¬ PhaseEquiv (v a) (v b)) : Φ.card = m :=
  le_antisymm (Φ.card_le_of_forall_exists_phaseEquiv v hcover)
    (Φ.le_card_of_pairwise_not_phaseEquiv v hmem hpair)

/-- Every quantum Latin square of order `1` has cardinality `1`. -/
theorem card_eq_one_of_order_one (Φ : QuantumLatinSquare 1) : Φ.card = 1 := by
  have hle : Φ.card ≤ 1 := by simpa using Φ.card_le_sq
  exact le_antisymm hle Φ.le_card

private lemma phaseEquiv_row0_of_inner_eq_zero (Φ : QuantumLatinSquare 2)
    {w : EuclideanSpace ℂ (Fin 2)} (hw : ‖w‖ = 1) (a b : Fin 2) (hab : a ≠ b)
    (ha : inner ℂ (Φ 0 a) w = 0) : PhaseEquiv w (Φ 0 b) := by
  have hsum := (Φ.rowOrthonormalBasis 0).sum_repr' w
  have huniv : (Finset.univ : Finset (Fin 2)) = {a, b} := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  rw [huniv, Finset.sum_pair hab, Φ.coe_rowOrthonormalBasis 0, ha, zero_smul, zero_add] at hsum
  exact (phaseEquiv_iff_exists_smul hw (Φ.norm_eq_one 0 b)).mpr ⟨inner ℂ (Φ 0 b) w, hsum⟩

/-- Every quantum Latin square of order `2` has cardinality `2`. -/
theorem card_eq_two_of_order_two (Φ : QuantumLatinSquare 2) : Φ.card = 2 := by
  refine le_antisymm ?_ Φ.le_card
  refine Φ.card_le_of_forall_exists_phaseEquiv (Φ 0) fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact ⟨0, phaseEquiv_refl _⟩
  · exact ⟨1, phaseEquiv_refl _⟩
  · exact ⟨1, phaseEquiv_row0_of_inner_eq_zero Φ (Φ.norm_eq_one 1 0) 0 1 (by decide)
      (by simpa using Φ.isQuantumLatinSquare.col_inner_eq_ite 0 0 1)⟩
  · exact ⟨0, phaseEquiv_row0_of_inner_eq_zero Φ (Φ.norm_eq_one 1 1) 1 0 (by decide)
      (by simpa using Φ.isQuantumLatinSquare.col_inner_eq_ite 1 0 1)⟩

end QuantumLatinSquare

end PaperLib
