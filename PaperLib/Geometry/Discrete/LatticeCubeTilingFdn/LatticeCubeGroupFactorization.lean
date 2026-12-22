module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic
public import PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorizationCore1

@[expose] public section

namespace PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization

/-!
# Lattice Hypercube Tilings and Finite Abelian Group Factorizations

This module formalizes lattice tilings of `ℝ^n` by translates of the half-open unit hypercube
`[0, 1)^n`, coordinate rationality and integrality normalization, and the equivalence between
facet-twin-free lattice hypercube tilings of `ℝ^n` and direct factorizations of finite abelian
groups into `n` cyclic subsets containing no subgroup factor.
-/

section RationalityNormalization

private lemma affine_const_of_abs_ge_one_near {r : ℕ} (c₀ : ℝ) (c : Fin r → ℝ)
    (α : Fin r → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hα : |c₀ + ∑ m : Fin r, c m * α m| = 1)
    (hge : ∀ t : Fin r → ℝ, (∀ m, |t m - α m| < ε) → 1 ≤ |c₀ + ∑ m : Fin r, c m * t m|) :
    ∀ t : Fin r → ℝ, c₀ + ∑ m : Fin r, c m * t m = c₀ + ∑ m : Fin r, c m * α m := by
  have hc : ∀ m : Fin r, c m = 0 := by
    intro m
    by_contra hcm
    set v : ℝ := c₀ + ∑ k : Fin r, c k * α k
    have hcm_abs : 0 < |c m| := abs_pos.mpr hcm
    set d : ℝ := min (ε / 2) (1 / (2 * |c m|))
    have hd_pos : 0 < d := lt_min (by linarith) (by positivity)
    have hd_lt : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    set δ : ℝ := -(v * c m / |c m|) * d
    have hδ_abs : |δ| = d := by
      simp only [δ, abs_mul, abs_neg, abs_div, abs_abs, hα, one_mul,
        div_self hcm_abs.ne', abs_of_pos hd_pos]
    have hnear : ∀ k : Fin r, |Function.update α m (α m + δ) k - α k| < ε := by
      intro k
      by_cases hkm : k = m
      · subst hkm
        simp [hδ_abs, hd_lt]
      · simp [Function.update_of_ne hkm, hε]
    have hsum : c₀ + ∑ k : Fin r, c k * Function.update α m (α m + δ) k = v + c m * δ := by
      have hdiff : ∑ k : Fin r, c k * Function.update α m (α m + δ) k -
          ∑ k : Fin r, c k * α k = c m * δ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
        · simp [mul_add]
        · intro k _ hkm
          simp [Function.update_of_ne hkm]
        · intro hm
          exact absurd (Finset.mem_univ m) hm
      dsimp only [v]
      linarith
    have hprod : c m * δ = -(v * (|c m| * d)) := by
      have hne : |c m| ≠ 0 := hcm_abs.ne'
      have hsq : c m * c m = |c m| * |c m| := by rw [← sq, ← sq, sq_abs]
      calc c m * δ = -(v * (c m * c m) / |c m| * d) := by dsimp only [δ]; ring
        _ = -(v * (|c m| * |c m|) / |c m| * d) := by rw [hsq]
        _ = -(v * (|c m| * d)) := by field_simp [hne]
    have hlt : |v + c m * δ| < 1 := by
      rw [hprod]
      have hfac : v + -(v * (|c m| * d)) = v * (1 - |c m| * d) := by ring
      rw [hfac, abs_mul, hα, one_mul]
      have h1 : 0 < |c m| * d := mul_pos hcm_abs hd_pos
      have h2 : |c m| * d ≤ 1 / 2 := by
        calc |c m| * d ≤ |c m| * (1 / (2 * |c m|)) := by gcongr; exact min_le_right _ _
          _ = 1 / 2 := by field_simp [hcm_abs.ne']
      rw [abs_of_pos (by linarith)]
      linarith
    have h1 := hge (Function.update α m (α m + δ)) hnear
    rw [hsum] at h1
    linarith
  intro t
  simp [hc]

private lemma exists_rat_affine_param {n : ℕ} (a : Fin n → ℝ) :
    ∃ (r : ℕ) (α : Fin r → ℝ) (c₀ : Fin n → ℚ) (c : Fin n → Fin r → ℚ),
      (∀ j : Fin n, a j = (c₀ j : ℝ) + ∑ m : Fin r, (c j m : ℝ) * α m) ∧
      (∀ (z : Fin n → ℤ) (q : ℚ), (∑ j : Fin n, a j * (z j : ℝ) = (q : ℝ)) →
        ∀ t : Fin r → ℝ,
          ∑ j : Fin n, ((c₀ j : ℝ) + ∑ m : Fin r, (c j m : ℝ) * t m) * (z j : ℝ) = (q : ℝ)) := by
  have h_ind : ∀ (n : ℕ) (a : Fin n → ℝ),
      ∃ (r : ℕ) (α : Fin r → ℝ) (c₀ : Fin n → ℚ) (c : Fin n → Fin r → ℚ),
        (∀ j : Fin n, a j = (c₀ j : ℝ) + ∑ m : Fin r, (c j m : ℝ) * α m) ∧
        (∀ (d₀ : ℚ) (d : Fin r → ℚ),
          (d₀ : ℝ) + ∑ m : Fin r, (d m : ℝ) * α m = 0 →
          d₀ = 0 ∧ ∀ m : Fin r, d m = 0) := by
    intro n
    induction n with
    | zero =>
      intro a
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      intro d₀ d h
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Rat.cast_eq_zero] at h
      exact ⟨h, fun m => m.elim0⟩
    | succ n ih =>
      intro a
      obtain ⟨r, α, c₀, c, ha, hlin⟩ := ih (fun j : Fin n => a j.castSucc)
      by_cases hdep : ∃ (d₀ : ℚ) (d : Fin r → ℚ),
          a (Fin.last n) = (d₀ : ℝ) + ∑ m : Fin r, (d m : ℝ) * α m
      · obtain ⟨d₀, d, hd⟩ := hdep
        refine ⟨r, α, Fin.snoc c₀ d₀, Fin.snoc c d, ?_, hlin⟩
        intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using hd
        · intro k
          simpa [Fin.snoc_castSucc] using ha k
      · refine ⟨r + 1, Fin.snoc α (a (Fin.last n)), Fin.snoc c₀ 0,
          Fin.snoc (fun j => Fin.snoc (c j) 0) (Fin.snoc 0 1), ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last, Fin.sum_univ_castSucc, Fin.snoc_castSucc]
          · intro k
            simpa [Fin.snoc_castSucc, Fin.sum_univ_castSucc, Fin.snoc_last] using ha k
        · intro d₀ d hsum
          rw [Fin.sum_univ_castSucc] at hsum
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
          have hdlast : d (Fin.last r) = 0 := by
            by_contra hne
            apply hdep
            refine ⟨-d₀ / d (Fin.last r), fun m => -d m.castSucc / d (Fin.last r), ?_⟩
            have hneR : (d (Fin.last r) : ℝ) ≠ 0 := by exact_mod_cast hne
            have hsum_div :
                ∑ m : Fin r, ((-d m.castSucc / d (Fin.last r) : ℚ) : ℝ) * α m =
                  -(∑ m : Fin r, (d m.castSucc : ℝ) * α m) / (d (Fin.last r) : ℝ) := by
              rw [← Finset.sum_neg_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun m _ => ?_
              push_cast
              ring
            rw [hsum_div]
            push_cast
            field_simp [hneR]
            linarith
          rw [hdlast, Rat.cast_zero, zero_mul, add_zero] at hsum
          obtain ⟨hd₀, hd'⟩ := hlin d₀ (fun m => d m.castSucc) hsum
          refine ⟨hd₀, fun m => ?_⟩
          refine Fin.lastCases ?_ ?_ m
          · exact hdlast
          · exact hd'
  obtain ⟨r, α, c₀, c, ha, hlin⟩ := h_ind n a
  refine ⟨r, α, c₀, c, ha, ?_⟩
  intro z q hz
  have h1 : ∀ t : Fin r → ℝ,
      ∑ j : Fin n, ((c₀ j : ℝ) + ∑ m : Fin r, (c j m : ℝ) * t m) * (z j : ℝ) =
        ((∑ j : Fin n, c₀ j * (z j : ℚ) : ℚ) : ℝ) +
          ∑ m : Fin r, ((∑ j : Fin n, c j m * (z j : ℚ) : ℚ) : ℝ) * t m := by
    intro t
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · push_cast
      rfl
    · refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hα_eq :
      ((∑ j : Fin n, c₀ j * (z j : ℚ) : ℚ) : ℝ) +
        ∑ m : Fin r, ((∑ j : Fin n, c j m * (z j : ℚ) : ℚ) : ℝ) * α m = (q : ℝ) := by
    rw [← h1 α]
    simpa only [← ha] using hz
  have hlin0 :
      (((∑ j : Fin n, c₀ j * (z j : ℚ)) - q : ℚ) : ℝ) +
        ∑ m : Fin r, ((∑ j : Fin n, c j m * (z j : ℚ) : ℚ) : ℝ) * α m = 0 := by
    rw [Rat.cast_sub]
    linarith [hα_eq]
  obtain ⟨hd₀, hd⟩ := hlin ((∑ j : Fin n, c₀ j * (z j : ℚ)) - q)
    (fun m => ∑ j : Fin n, c j m * (z j : ℚ)) hlin0
  have hc₀q : ∑ j : Fin n, c₀ j * (z j : ℚ) = q := sub_eq_zero.mp hd₀
  intro t
  rw [h1 t, hc₀q]
  have hzero : ∀ m : Fin r, ((∑ j : Fin n, c j m * (z j : ℚ) : ℚ) : ℝ) * t m = 0 := by
    intro m
    rw [hd m, Rat.cast_zero, zero_mul]
  simp only [hzero, Finset.sum_const_zero, add_zero]

private lemma matrix_packing_stable_of_eq_on_unit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : A.det ≠ 0)
    (hpack : ∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, 1 ≤ |matrixIntHom A z i|)
    (htwin : ∀ (j : Fin n) (z : Fin n → ℤ), matrixIntHom A z ≠ Pi.single j (1 : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |B i j - A i j| < δ) →
      (∀ z : Fin n → ℤ, (∀ i, |matrixIntHom A z i| ≤ 1) →
        ∀ i, |matrixIntHom A z i| = 1 → matrixIntHom B z i = matrixIntHom A z i) →
      B.det ≠ 0 ∧
      (∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, 1 ≤ |matrixIntHom B z i|) ∧
      (∀ (j : Fin n) (z : Fin n → ℤ), matrixIntHom B z ≠ Pi.single j (1 : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, zero_lt_one, fun B _ _ => ⟨?_, ?_, ?_⟩⟩
    · simp
    · intro z hz
      exact absurd (Subsingleton.elim z 0) hz
    · intro j
      exact j.elim0
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hAinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAunit
  let f : (Fin n → ℝ) → ℝ := fun v => Finset.univ.sup' hne (fun i => |v i|)
  have hle_f : ∀ (v : Fin n → ℝ) (i : Fin n), |v i| ≤ f v :=
    fun v i => Finset.le_sup' (fun i => |v i|) (Finset.mem_univ i)
  have hf_nonneg : ∀ v : Fin n → ℝ, 0 ≤ f v := by
    intro v
    obtain ⟨i, _⟩ := hne
    exact le_trans (abs_nonneg _) (hle_f v i)
  have hpackL : ∀ v ∈ (matrixIntHom A).range, (∀ i : Fin n, |v i| < 1) → v = 0 := by
    rintro v ⟨z, rfl⟩ hsmall
    by_cases hz : z = 0
    · subst hz
      simp
    · obtain ⟨i, hi⟩ := hpack z hz
      linarith [hsmall i]
  have hfin2 : Set.Finite {v : Fin n → ℝ | v ∈ (matrixIntHom A).range ∧ ∀ i : Fin n, |v i| ≤ 2} :=
    finite_bounded_of_packing hpackL 2
  let S_out : Set (Fin n → ℝ) :=
    {v | v ∈ (matrixIntHom A).range ∧ (∀ i, |v i| ≤ 2) ∧ ∃ i, 1 < |v i|}
  have hS_out_fin : S_out.Finite := hfin2.subset (fun v hv => ⟨hv.1, hv.2.1⟩)
  have hγ_exists : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ v ∈ S_out, 1 + γ ≤ f v := by
    by_cases hne_out : hS_out_fin.toFinset.Nonempty
    · refine ⟨min 1 (hS_out_fin.toFinset.inf' hne_out (fun v => f v - 1)), ?_, min_le_left _ _, ?_⟩
      · rw [lt_min_iff]
        refine ⟨zero_lt_one, ?_⟩
        rw [Finset.lt_inf'_iff]
        intro v hv
        rw [Set.Finite.mem_toFinset] at hv
        obtain ⟨i, hi⟩ := hv.2.2
        linarith [hle_f v i]
      · intro v hv
        have hv' : v ∈ hS_out_fin.toFinset := hS_out_fin.mem_toFinset.mpr hv
        have hinf : hS_out_fin.toFinset.inf' hne_out (fun v => f v - 1) ≤ f v - 1 :=
          Finset.inf'_le (fun v => f v - 1) hv'
        have hmin : min 1 (hS_out_fin.toFinset.inf' hne_out (fun v => f v - 1)) ≤ f v - 1 :=
          le_trans (min_le_right _ _) hinf
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_out
      refine ⟨1, zero_lt_one, le_rfl, ?_⟩
      intro v hv
      have hv' : v ∈ hS_out_fin.toFinset := hS_out_fin.mem_toFinset.mpr hv
      simp [hne_out] at hv'
  obtain ⟨γ, hγ_pos, hγ_le, hγ_bound⟩ := hγ_exists
  have hgap : ∀ v ∈ (matrixIntHom A).range, 1 < f v → 1 + γ ≤ f v := by
    intro v hv hfv
    by_cases hle2 : ∀ i, |v i| ≤ 2
    · have hex : ∃ i, 1 < |v i| := by
        rcases Finset.exists_mem_eq_sup' hne (fun i => |v i|) with ⟨i, _, hi⟩
        exact ⟨i, by linarith⟩
      exact hγ_bound v ⟨hv, hle2, hex⟩
    · push Not at hle2
      obtain ⟨i, hi⟩ := hle2
      linarith [hle_f v i]
  let S_1 : Set (Fin n → ℝ) :=
    {v | v ∈ (matrixIntHom A).range ∧ ∀ i, |v i| ≤ 1}
  have hS_1_fin : S_1.Finite :=
    hfin2.subset (fun v hv => ⟨hv.1, fun i => le_trans (hv.2 i) (by norm_num)⟩)
  let P : Finset ((Fin n → ℝ) × Fin n) := hS_1_fin.toFinset ×ˢ Finset.univ
  let g : (Fin n → ℝ) × Fin n → ℝ :=
    fun p => Finset.univ.sup' hne (fun i => |p.1 i - (Pi.single p.2 (1 : ℝ) : Fin n → ℝ) i|)
  have hη_exists : ∃ η : ℝ, 0 < η ∧ ∀ v ∈ S_1, ∀ j : Fin n, ∃ i : Fin n,
      η ≤ |v i - (Pi.single j (1 : ℝ) : Fin n → ℝ) i| := by
    by_cases hPne : P.Nonempty
    · refine ⟨P.inf' hPne g, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro p hp
        have hv : p.1 ∈ S_1 := by
          simpa [P] using hp
        rcases hv.1 with ⟨z, hz⟩
        have hne_single : p.1 ≠ Pi.single p.2 (1 : ℝ) := by
          rw [← hz]
          exact htwin p.2 z
        have hex : ∃ i, p.1 i ≠ (Pi.single p.2 (1 : ℝ) : Fin n → ℝ) i := by
          by_contra hall
          push Not at hall
          exact hne_single (funext hall)
        obtain ⟨i, hi⟩ := hex
        have hpos : 0 < |p.1 i - (Pi.single p.2 (1 : ℝ) : Fin n → ℝ) i| :=
          abs_pos.mpr (sub_ne_zero.mpr hi)
        exact lt_of_lt_of_le hpos
          (Finset.le_sup' (fun i => |p.1 i - (Pi.single p.2 (1 : ℝ) : Fin n → ℝ) i|)
            (Finset.mem_univ i))
      · intro v hv j
        have hp : (v, j) ∈ P := by
          simp [P, hv]
        have hinf : P.inf' hPne g ≤ g (v, j) := Finset.inf'_le g hp
        rcases Finset.exists_mem_eq_sup' hne
            (fun i => |v i - (Pi.single j (1 : ℝ) : Fin n → ℝ) i|) with ⟨i, _, hi⟩
        exact ⟨i, by linarith⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hPne
      refine ⟨1, zero_lt_one, ?_⟩
      intro v hv j
      have hp : (v, j) ∈ P := by simp [P, hv]
      simp [hPne] at hp
  obtain ⟨η, hη_pos, hη_bound⟩ := hη_exists
  let C : ℝ := 1 + ∑ j : Fin n, ∑ k : Fin n, |A⁻¹ j k|
  have hC_pos : 0 < C := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, |A⁻¹ j k| :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _
    linarith
  let δ : ℝ := min (γ / (1 + γ)) η / (2 * C)
  have hδ_pos : 0 < δ := by
    have hmin_pos : 0 < min (γ / (1 + γ)) η :=
      lt_min (div_pos hγ_pos (by linarith)) hη_pos
    exact div_pos hmin_pos (by linarith)
  have hδC_lt_γ : δ * C < γ / (1 + γ) := by
    have h1 : δ * C = min (γ / (1 + γ)) η / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hC_pos]
    rw [h1]
    have h2 : min (γ / (1 + γ)) η ≤ γ / (1 + γ) := min_le_left _ _
    have h3 : 0 < γ / (1 + γ) := div_pos hγ_pos (by linarith)
    linarith
  have hδC_lt_one : δ * C < 1 := by
    have h1 : γ / (1 + γ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hδC_lt_η : δ * C < η := by
    have h1 : δ * C = min (γ / (1 + γ)) η / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hC_pos]
    rw [h1]
    have h2 : min (γ / (1 + γ)) η ≤ η := min_le_right _ _
    linarith
  refine ⟨δ, hδ_pos, ?_⟩
  intro B hBclose hBeq
  have hdiff_bound : ∀ (u : Fin n → ℝ) (i : Fin n),
      |(B.mulVec u) i - (A.mulVec u) i| ≤ δ * C * f (A.mulVec u) := by
    intro u i
    have hu_eq : u = A⁻¹.mulVec (A.mulVec u) := by
      rw [Matrix.mulVec_mulVec, hAinv_mul, Matrix.one_mulVec]
    have hu_bound : ∀ j : Fin n, |u j| ≤ (∑ k : Fin n, |A⁻¹ j k|) * f (A.mulVec u) := by
      intro j
      calc |u j| = |(A⁻¹.mulVec (A.mulVec u)) j| := by rw [← hu_eq]
        _ = |∑ k : Fin n, A⁻¹ j k * (A.mulVec u) k| := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ k : Fin n, |A⁻¹ j k * (A.mulVec u) k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin n, |A⁻¹ j k| * |(A.mulVec u) k| := by
            refine Finset.sum_congr rfl fun k _ => abs_mul _ _
        _ ≤ ∑ k : Fin n, |A⁻¹ j k| * f (A.mulVec u) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_left (hle_f _ k) (abs_nonneg _)
        _ = (∑ k : Fin n, |A⁻¹ j k|) * f (A.mulVec u) := by rw [Finset.sum_mul]
    have hdiff_eq : (B.mulVec u) i - (A.mulVec u) i = ∑ j : Fin n, (B i j - A i j) * u j := by
      simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    calc |(B.mulVec u) i - (A.mulVec u) i|
        = |∑ j : Fin n, (B i j - A i j) * u j| := by rw [hdiff_eq]
      _ ≤ ∑ j : Fin n, |(B i j - A i j) * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |B i j - A i j| * |u j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin n, δ * ((∑ k : Fin n, |A⁻¹ j k|) * f (A.mulVec u)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul (le_of_lt (hBclose i j)) (hu_bound j) (abs_nonneg _) (le_of_lt hδ_pos)
      _ = δ * (∑ j : Fin n, ∑ k : Fin n, |A⁻¹ j k|) * f (A.mulVec u) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ ≤ δ * C * f (A.mulVec u) := by
          have hsum_le_C : ∑ j : Fin n, ∑ k : Fin n, |A⁻¹ j k| ≤ C := by
            dsimp [C]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le_C (le_of_lt hδ_pos)) (hf_nonneg _)
  have hBdet : B.det ≠ 0 := by
    intro hBdet0
    rw [← Matrix.exists_mulVec_eq_zero_iff] at hBdet0
    obtain ⟨u, hu0, hBu0⟩ := hBdet0
    have hAu0 : A.mulVec u ≠ 0 := by
      intro hAu
      have : u = 0 := by
        calc u = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec u := by rw [Matrix.one_mulVec]
          _ = (A⁻¹ * A).mulVec u := by rw [hAinv_mul]
          _ = A⁻¹.mulVec (A.mulVec u) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hAu, Matrix.mulVec_zero]
      exact hu0 this
    have hf_pos : 0 < f (A.mulVec u) := by
      have hex : ∃ i, (A.mulVec u) i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hAu0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact lt_of_lt_of_le (abs_pos.mpr hi) (hle_f _ i)
    rcases Finset.exists_mem_eq_sup' hne (fun i => |(A.mulVec u) i|) with ⟨i, _, hi⟩
    have hstep := hdiff_bound u i
    have hBi : (B.mulVec u) i = 0 := congr_fun hBu0 i
    rw [hBi, zero_sub, abs_neg] at hstep
    have hlt : δ * C * f (A.mulVec u) < f (A.mulVec u) := by
      nlinarith
    linarith
  have hgt_one : ∀ z : Fin n → ℤ, 1 < f (matrixIntHom A z) →
      ∃ i : Fin n, 1 < |matrixIntHom B z i| := by
    intro z hfz
    have hfz_ge : 1 + γ ≤ f (matrixIntHom A z) :=
      hgap (matrixIntHom A z) ⟨z, rfl⟩ hfz
    rcases Finset.exists_mem_eq_sup' hne (fun i => |matrixIntHom A z i|) with ⟨i, _, hi⟩
    refine ⟨i, ?_⟩
    have hstep := hdiff_bound (fun j => (z j : ℝ)) i
    change |matrixIntHom B z i - matrixIntHom A z i| ≤ δ * C * f (matrixIntHom A z) at hstep
    have htri : |matrixIntHom A z i| - |matrixIntHom B z i| ≤
        |matrixIntHom B z i - matrixIntHom A z i| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have h1 : (1 - δ * C) * f (matrixIntHom A z) ≤ |matrixIntHom B z i| := by
      linarith
    have h2 : 1 < (1 - δ * C) * (1 + γ) := by
      have hmul : δ * C * (1 + γ) < γ := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + γ)).mp hδC_lt_γ
      linarith
    have h3 : (1 - δ * C) * (1 + γ) ≤ (1 - δ * C) * f (matrixIntHom A z) :=
      mul_le_mul_of_nonneg_left hfz_ge (by linarith)
    linarith
  refine ⟨hBdet, ?_, ?_⟩
  · intro z hz
    by_cases hle1 : ∀ i : Fin n, |matrixIntHom A z i| ≤ 1
    · obtain ⟨i, hi⟩ := hpack z hz
      have heq1 : |matrixIntHom A z i| = 1 := le_antisymm (hle1 i) hi
      refine ⟨i, ?_⟩
      rw [hBeq z hle1 i heq1, heq1]
    · push Not at hle1
      obtain ⟨i, hi⟩ := hle1
      have hfz : 1 < f (matrixIntHom A z) := lt_of_lt_of_le hi (hle_f _ i)
      obtain ⟨k, hk⟩ := hgt_one z hfz
      exact ⟨k, le_of_lt hk⟩
  · intro j z
    by_cases hle1 : ∀ i : Fin n, |matrixIntHom A z i| ≤ 1
    · have hv_mem : matrixIntHom A z ∈ S_1 := ⟨⟨z, rfl⟩, hle1⟩
      obtain ⟨i, hi⟩ := hη_bound (matrixIntHom A z) hv_mem j
      intro heq
      have hstep := hdiff_bound (fun k => (z k : ℝ)) i
      change |matrixIntHom B z i - matrixIntHom A z i| ≤ δ * C * f (matrixIntHom A z) at hstep
      have hfz_le : f (matrixIntHom A z) ≤ 1 := by
        exact Finset.sup'_le hne _ (fun k _ => hle1 k)
      have hδC_nonneg : 0 ≤ δ * C := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hC_pos)
      have hsmall : |matrixIntHom B z i - matrixIntHom A z i| ≤ δ * C :=
        le_trans hstep (by nlinarith)
      have hBi : matrixIntHom B z i = (Pi.single j (1 : ℝ) : Fin n → ℝ) i := congr_fun heq i
      rw [hBi, abs_sub_comm] at hsmall
      linarith
    · push Not at hle1
      obtain ⟨i, hi⟩ := hle1
      have hfz : 1 < f (matrixIntHom A z) := lt_of_lt_of_le hi (hle_f _ i)
      obtain ⟨k, hk⟩ := hgt_one z hfz
      intro heq
      have hBk : matrixIntHom B z k = (Pi.single j (1 : ℝ) : Fin n → ℝ) k := congr_fun heq k
      rw [hBk] at hk
      by_cases hkj : k = j
      · subst hkj
        simp at hk
      · simp [Pi.single_eq_of_ne hkj] at hk
        linarith

/-- Single-row rationality deformation step: given a matrix `A` with `|det A| = 1` generating a
facet-twin-free lattice cube packing and a row index `i₀`, there exists a matrix `B` agreeing
with `A` outside row `i₀` whose `i₀`-th row is entirely rational, while preserving `|det B| = 1`,
the packing condition, and facet-twin-freeness. -/
lemma row_rationalization_step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : |A.det| = 1)
    (hpack : ∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, 1 ≤ |matrixIntHom A z i|)
    (htwin : ∀ (j : Fin n) (z : Fin n → ℤ), matrixIntHom A z ≠ Pi.single j (1 : ℝ))
    (i₀ : Fin n) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i ≠ i₀, ∀ j, B i j = A i j) ∧
      (∀ j, ∃ q : ℚ, (q : ℝ) = B i₀ j) ∧
      |B.det| = 1 ∧
      (∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, 1 ≤ |matrixIntHom B z i|) ∧
      (∀ (j : Fin n) (z : Fin n → ℤ), matrixIntHom B z ≠ Pi.single j (1 : ℝ)) := by
  have hdet_ne : A.det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdet
    norm_num at hdet
  obtain ⟨δ, hδ, hstab⟩ := matrix_packing_stable_of_eq_on_unit hdet_ne hpack htwin
  obtain ⟨r, α, c₀, c, hα_eq, hrel⟩ := exists_rat_affine_param (A i₀)
  let B_t (t : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    A.updateRow i₀ (fun j => (c₀ j : ℝ) + ∑ m : Fin r, (c j m : ℝ) * t m)
  have hBα : B_t α = A := by
    ext i j
    by_cases hi : i = i₀
    · subst i
      simp [B_t, Matrix.updateRow_self, hα_eq]
    · simp [B_t, Matrix.updateRow_ne hi]
  have hB_unit : ∀ (t : Fin r → ℝ) (z : Fin n → ℤ),
      (∀ i, |matrixIntHom A z i| ≤ 1) →
      ∀ i, |matrixIntHom A z i| = 1 → matrixIntHom (B_t t) z i = matrixIntHom A z i := by
    intro t z _ i hi
    by_cases hi₀ : i = i₀
    · subst i
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi with h1 | h1
      · have hq := hrel z 1 (by simpa [matrixIntHom, Matrix.mulVec, dotProduct] using h1) t
        rw [h1]
        simpa [B_t, matrixIntHom, Matrix.mulVec, dotProduct, Matrix.updateRow_self] using hq
      · have hq := hrel z (-1) (by simpa [matrixIntHom, Matrix.mulVec, dotProduct] using h1) t
        rw [h1]
        simpa [B_t, matrixIntHom, Matrix.mulVec, dotProduct, Matrix.updateRow_self] using hq
    · simp [B_t, matrixIntHom, Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi₀]
  let M : ℝ := 1 + ∑ j : Fin n, ∑ m : Fin r, |(c j m : ℝ)|
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ j : Fin n, ∑ m : Fin r, |(c j m : ℝ)| :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun m _ => abs_nonneg _
    linarith
  let ε : ℝ := δ / M
  have hε : 0 < ε := div_pos hδ hM
  have hB_close : ∀ t : Fin r → ℝ, (∀ m, |t m - α m| < ε) →
      ∀ i j, |B_t t i j - A i j| < δ := by
    intro t ht i j
    by_cases hi : i = i₀
    · subst i
      have hdiff : B_t t i₀ j - A i₀ j = ∑ m : Fin r, (c j m : ℝ) * (t m - α m) := by
        simp only [B_t, Matrix.updateRow_self, hα_eq j]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hdiff]
      have hle1 : |∑ m : Fin r, (c j m : ℝ) * (t m - α m)| ≤
          ∑ m : Fin r, |(c j m : ℝ)| * |t m - α m| := by
        calc |∑ m : Fin r, (c j m : ℝ) * (t m - α m)|
            ≤ ∑ m : Fin r, |(c j m : ℝ) * (t m - α m)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ m : Fin r, |(c j m : ℝ)| * |t m - α m| := by
              refine Finset.sum_congr rfl fun m _ => abs_mul _ _
      have hle2 : ∑ m : Fin r, |(c j m : ℝ)| * |t m - α m| ≤
          (∑ m : Fin r, |(c j m : ℝ)|) * ε := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (le_of_lt (ht m)) (abs_nonneg _)
      have hlt : ∑ m : Fin r, |(c j m : ℝ)| < M := by
        have hle3 : ∑ m : Fin r, |(c j m : ℝ)| ≤ ∑ j' : Fin n, ∑ m : Fin r, |(c j' m : ℝ)| :=
          Finset.single_le_sum (f := fun j' => ∑ m : Fin r, |(c j' m : ℝ)|)
            (fun j' _ => Finset.sum_nonneg fun m _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      have hlt2 : (∑ m : Fin r, |(c j m : ℝ)|) * ε < M * ε :=
        mul_lt_mul_of_pos_right hlt hε
      have hMe : M * ε = δ := mul_div_cancel₀ δ (ne_of_gt hM)
      linarith
    · simp [B_t, Matrix.updateRow_ne hi, hδ]
  let d₀ : ℝ := (A.updateRow i₀ (fun j => (c₀ j : ℝ))).det
  let d : Fin r → ℝ := fun m => (A.updateRow i₀ (fun j => (c j m : ℝ))).det
  have hdet_affine : ∀ t : Fin r → ℝ, (B_t t).det = d₀ + ∑ m : Fin r, d m * t m := by
    intro t
    have hrow : (fun j : Fin n => (c₀ j : ℝ) + ∑ m : Fin r, (c j m : ℝ) * t m) =
        (fun j => (c₀ j : ℝ)) + ∑ m : Fin r, t m • (fun j => (c j m : ℝ)) := by
      ext j
      simp [Finset.sum_apply, mul_comm]
    have hsum : ∀ s : Finset (Fin r),
        (A.updateRow i₀ (∑ m ∈ s, t m • fun j => (c j m : ℝ))).det = ∑ m ∈ s, d m * t m := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 : (0 : Fin n → ℝ) = (0 : ℝ) • (0 : Fin n → ℝ) := by simp
        rw [h0, Matrix.det_updateRow_smul, zero_mul]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Matrix.det_updateRow_add, ih, Finset.sum_cons,
          Matrix.det_updateRow_smul, mul_comm]
    change (A.updateRow i₀ (fun j => (c₀ j : ℝ) + ∑ m : Fin r, (c j m : ℝ) * t m)).det = _
    rw [hrow, Matrix.det_updateRow_add, hsum]
  have hdet_const : ∀ t : Fin r → ℝ, (B_t t).det = A.det := by
    have hα_abs : |d₀ + ∑ m : Fin r, d m * α m| = 1 := by
      rw [← hdet_affine α, hBα]
      exact hdet
    have hge : ∀ t : Fin r → ℝ, (∀ m, |t m - α m| < ε) → 1 ≤ |d₀ + ∑ m : Fin r, d m * t m| := by
      intro t ht
      rw [← hdet_affine t]
      obtain ⟨hBdet, hBpack, _⟩ := hstab (B_t t) (hB_close t ht) (hB_unit t)
      exact matrix_packing_det_ge_one hBdet hBpack
    have hconst := affine_const_of_abs_ge_one_near d₀ d α ε hε hα_abs hge
    intro t
    rw [hdet_affine t, hconst t, ← hdet_affine α, hBα]
  have hrat_ex : ∀ m : Fin r, ∃ q : ℚ, |(q : ℝ) - α m| < ε := by
    intro m
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show α m - ε < α m + ε by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat_ex
  let tq : Fin r → ℝ := fun m => (q m : ℝ)
  obtain ⟨_, hBpack, hBtwin⟩ := hstab (B_t tq) (hB_close tq hq) (hB_unit tq)
  refine ⟨B_t tq, ?_, ?_, ?_, hBpack, hBtwin⟩
  · intro i hi j
    simp [B_t, Matrix.updateRow_ne hi]
  · intro j
    refine ⟨c₀ j + ∑ m : Fin r, c j m * q m, ?_⟩
    simp [B_t, tq, Matrix.updateRow_self]
  · rw [hdet_const tq, hdet]

/-- Coordinate rationality normalization: if `ℝ^n` admits a facet-twin-free lattice cube tiling,
then it admits a rational facet-twin-free lattice cube tiling. -/
theorem exists_rational_tiling_of_tiling {n : ℕ} {L : AddSubgroup (Fin n → ℝ)}
    (hL : IsLatticeCubeTiling L) (htwin : IsFacetTwinFree L) :
    ∃ L' : AddSubgroup (Fin n → ℝ),
      IsLatticeCubeTiling L' ∧ IsFacetTwinFree L' ∧ IsRationalLattice L' := by
  obtain ⟨A, hdetA, hLA⟩ := isLatticeCubeTiling_exists_matrix hL
  have hdetA_ne : A.det ≠ 0 := by
    intro h0
    simp [h0] at hdetA
  have hpackA : ∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, 1 ≤ |matrixIntHom A z i| := by
    intro z hz
    by_contra h
    push Not at h
    have hmem : matrixIntHom A z ∈ L := by
      rw [← SetLike.mem_coe, hLA]
      exact ⟨z, rfl⟩
    have hzero : matrixIntHom A z = 0 := isLatticeCubeTiling_packing hL hmem h
    have hmul : A⁻¹.mulVec (A.mulVec (fun j => (z j : ℝ))) = 0 := by
      change A⁻¹.mulVec (matrixIntHom A z) = 0
      rw [hzero, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA_ne),
      Matrix.one_mulVec] at hmul
    apply hz
    ext j
    have hj : (z j : ℝ) = 0 := congrFun hmul j
    exact_mod_cast hj
  have htwinA : ∀ (j : Fin n) (z : Fin n → ℤ), matrixIntHom A z ≠ Pi.single j (1 : ℝ) := by
    intro j z hz
    apply htwin j
    rw [← SetLike.mem_coe, hLA]
    exact ⟨z, hz⟩
  have hstep : ∀ m ≤ n, ∃ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i : Fin n, i.val < m → ∀ j, ∃ q : ℚ, (q : ℝ) = B i j) ∧
      |B.det| = 1 ∧
      (∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, 1 ≤ |matrixIntHom B z i|) ∧
      (∀ (j : Fin n) (z : Fin n → ℤ), matrixIntHom B z ≠ Pi.single j (1 : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨A, fun i hi => absurd hi (Nat.not_lt_zero _), hdetA, hpackA, htwinA⟩
    | succ m ih =>
      intro hm
      obtain ⟨B, hratB, hdetB, hpackB, htwinB⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨B', heq, hrat_m, hdetB', hpackB', htwinB'⟩ :=
        row_rationalization_step hdetB hpackB htwinB ⟨m, hm⟩
      refine ⟨B', ?_, hdetB', hpackB', htwinB'⟩
      intro i hi j
      by_cases him : i = ⟨m, hm⟩
      · subst him
        exact hrat_m j
      · rw [heq i him j]
        have hilt : i.val < m := by
          have hne : i.val ≠ m := fun h => him (Fin.ext h)
          omega
        exact hratB i hilt j
  obtain ⟨B, hratB, hdetB, hpackB, htwinB⟩ := hstep n le_rfl
  refine ⟨(matrixIntHom B).range, matrix_packing_det_eq_one_tiling hdetB hpackB, ?_, ?_⟩
  · intro j ⟨z, hz⟩
    exact htwinB j z hz
  · intro v ⟨z, hz⟩ i
    choose q hq using fun j => hratB i i.isLt j
    refine ⟨∑ j : Fin n, q j * (z j : ℚ), ?_⟩
    rw [← hz]
    simp [matrixIntHom, Matrix.mulVec, dotProduct, hq]

end RationalityNormalization

section IntegralityNormalization

/-- Every rational lattice cube tiling `L ≤ ℝ^n` admits a common integer denominator `M ≥ 2`
such that `M • v ∈ ℤ^n` for all `v ∈ L`. -/
lemma rational_lattice_exists_common_denom {n : ℕ} {L : AddSubgroup (Fin n → ℝ)}
    (hL : IsLatticeCubeTiling L) (hrat : IsRationalLattice L) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ v ∈ L, ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = (M : ℝ) * v i := by
  obtain ⟨A, -, hrange⟩ := isLatticeCubeTiling_exists_matrix hL
  have hA_rat : ∀ i j : Fin n, ∃ q : ℚ, (q : ℝ) = A i j := by
    intro i j
    have hmem : matrixIntHom A (Pi.single j 1) ∈ L := by
      change matrixIntHom A (Pi.single j 1) ∈ (L : Set (Fin n → ℝ))
      rw [hrange]
      exact ⟨Pi.single j 1, rfl⟩
    obtain ⟨q, hq⟩ := hrat _ hmem i
    refine ⟨q, hq.trans ?_⟩
    simp [matrixIntHom, Matrix.mulVec, dotProduct, Pi.single_apply]
  choose Q hQ using hA_rat
  let D : ℕ := ∏ i : Fin n, ∏ j : Fin n, (Q i j).den
  let M : ℕ := 2 * D
  have hD_pos : 0 < D :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (Q i j).pos
  have hdvd : ∀ i j : Fin n, (Q i j).den ∣ M := fun i j =>
    dvd_mul_of_dvd_right
      (dvd_trans (Finset.dvd_prod_of_mem (fun j => (Q i j).den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i => ∏ j : Fin n, (Q i j).den) (Finset.mem_univ i))) 2
  have hMA_int : ∀ i j : Fin n, ∃ c : ℤ, (c : ℝ) = (M : ℝ) * A i j := by
    intro i j
    obtain ⟨k, hk⟩ := hdvd i j
    refine ⟨(k : ℤ) * (Q i j).num, ?_⟩
    rw [← hQ i j, hk, Rat.cast_def]
    have hden : ((Q i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q i j).den_nz
    push_cast
    field_simp
  choose C hC using hMA_int
  refine ⟨M, by omega, fun v hv i => ?_⟩
  have hv' : v ∈ Set.range (matrixIntHom A) := by rwa [← hrange]
  obtain ⟨z, rfl⟩ := hv'
  refine ⟨∑ j : Fin n, C i j * z j, ?_⟩
  simp only [matrixIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Int.cast_sum, Int.cast_mul, hC, Finset.mul_sum, mul_assoc]

/-- Integrality normalization: an integer lattice `L_Z ≤ ℤ^n` tiles `ℤ^n` by the discrete box
`∏ i, {0, ..., k i - 1}` if and only if its rescaling by `1 / k i` tiles `ℝ^n` by `[0, 1)^n`. -/
lemma discreteBoxTiling_iff_scaled_latticeCubeTiling {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 0 < k i) (L_Z : AddSubgroup (Fin n → ℤ)) :
    IsDiscreteBoxTiling k L_Z ↔ IsLatticeCubeTiling (L_Z.map (scaleInvHom k)) := by
  have hk_pos : ∀ i : Fin n, (0 : ℝ) < (k i : ℝ) := fun i => Nat.cast_pos.mpr (hk i)
  have hinj : Function.Injective (scaleInvHom k) := by
    intro z₁ z₂ h
    ext i
    have hi : (z₁ i : ℝ) / (k i : ℝ) = (z₂ i : ℝ) / (k i : ℝ) := congr_fun h i
    have hki : (k i : ℝ) ≠ 0 := (hk_pos i).ne'
    exact_mod_cast (div_left_inj₀ hki).mp hi
  have hmem : ∀ (x : Fin n → ℝ) (w : Fin n → ℤ),
      x - scaleInvHom k w ∈ unitCube n ↔
        ∀ i : Fin n, 0 ≤ ⌊(k i : ℝ) * x i⌋ - w i ∧ ⌊(k i : ℝ) * x i⌋ - w i < (k i : ℤ) := by
    intro x w
    simp only [unitCube, Set.mem_ofPred_eq, Pi.sub_apply, scaleInvHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    constructor
    · intro h i
      have hki : (0 : ℝ) < (k i : ℝ) := hk_pos i
      obtain ⟨h0, h1⟩ := h i
      have hle : (w i : ℝ) ≤ (k i : ℝ) * x i := by
        have := mul_le_mul_of_nonneg_left h0 hki.le
        rw [mul_zero, mul_sub, mul_div_cancel₀ _ hki.ne'] at this
        linarith
      have hlt : (k i : ℝ) * x i < ((w i + (k i : ℤ) : ℤ) : ℝ) := by
        have := mul_lt_mul_of_pos_left h1 hki
        rw [mul_one, mul_sub, mul_div_cancel₀ _ hki.ne'] at this
        push_cast
        linarith
      have h1' : w i ≤ ⌊(k i : ℝ) * x i⌋ := Int.le_floor.mpr hle
      have h2' : ⌊(k i : ℝ) * x i⌋ < w i + (k i : ℤ) := Int.floor_lt.mpr hlt
      omega
    · intro h i
      have hki : (0 : ℝ) < (k i : ℝ) := hk_pos i
      obtain ⟨h0, h1⟩ := h i
      have hle : (w i : ℝ) ≤ (k i : ℝ) * x i := Int.le_floor.mp (by omega)
      have hlt : (k i : ℝ) * x i < ((w i + (k i : ℤ) : ℤ) : ℝ) := Int.floor_lt.mp (by omega)
      push_cast at hlt
      constructor
      · have : 0 ≤ (k i : ℝ) * (x i - (w i : ℝ) / (k i : ℝ)) := by
          rw [mul_sub, mul_div_cancel₀ _ hki.ne']
          linarith
        exact nonneg_of_mul_nonneg_right this hki
      · have : (k i : ℝ) * (x i - (w i : ℝ) / (k i : ℝ)) < (k i : ℝ) * 1 := by
          rw [mul_sub, mul_div_cancel₀ _ hki.ne', mul_one]
          linarith
        exact lt_of_mul_lt_mul_left this hki.le
  constructor
  · intro h x
    let z : Fin n → ℤ := fun i => ⌊(k i : ℝ) * x i⌋
    obtain ⟨w, ⟨hwL, hwBox⟩, hwUniq⟩ := h z
    refine ⟨scaleInvHom k w, ⟨⟨w, hwL, rfl⟩, (hmem x w).mpr hwBox⟩, ?_⟩
    rintro v ⟨⟨w', hw'L, rfl⟩, hvCube⟩
    have hw' : w' = w := hwUniq w' ⟨hw'L, (hmem x w').mp hvCube⟩
    rw [hw']
  · intro h z
    let x : Fin n → ℝ := scaleInvHom k z
    have hfloor : ∀ i : Fin n, ⌊(k i : ℝ) * x i⌋ = z i := by
      intro i
      have hki : (k i : ℝ) ≠ 0 := (hk_pos i).ne'
      change ⌊(k i : ℝ) * ((z i : ℝ) / (k i : ℝ))⌋ = z i
      rw [mul_div_cancel₀ _ hki, Int.floor_intCast]
    obtain ⟨v, ⟨⟨w, hwL, rfl⟩, hvCube⟩, hvUniq⟩ := h x
    have hwBox : ∀ i : Fin n, 0 ≤ z i - w i ∧ z i - w i < (k i : ℤ) := by
      intro i
      simpa only [hfloor i] using (hmem x w).mp hvCube i
    refine ⟨w, ⟨hwL, hwBox⟩, ?_⟩
    rintro w' ⟨hw'L, hw'Box⟩
    have hv'Cube : x - scaleInvHom k w' ∈ unitCube n := by
      rw [hmem x w']
      intro i
      simpa only [hfloor i] using hw'Box i
    exact hinj (hvUniq (scaleInvHom k w') ⟨⟨w', hw'L, rfl⟩, hv'Cube⟩)

/-- A rescaled integer lattice `L_Z.map (scaleInvHom k)` is facet-twin-free if and only if
`L_Z` contains no vector `k i • e_i`. -/
lemma scaled_latticeCubeTiling_facetTwinFree_iff {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 0 < k i) (L_Z : AddSubgroup (Fin n → ℤ)) :
    IsFacetTwinFree (L_Z.map (scaleInvHom k)) ↔
      ∀ i : Fin n, Pi.single i (k i : ℤ) ∉ L_Z := by
  unfold IsFacetTwinFree
  refine forall_congr' fun i => not_congr ?_
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨z, hz, hzeq⟩
    have hEq : z = Pi.single i (k i : ℤ) := by
      ext j
      have hj := congr_fun hzeq j
      simp only [scaleInvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hj
      have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk j).ne'
      by_cases hji : j = i
      · subst hji
        simp only [Pi.single_eq_same] at hj ⊢
        rw [div_eq_one_iff_eq hkj] at hj
        exact_mod_cast hj
      · simp only [Pi.single_eq_of_ne hji] at hj ⊢
        rw [div_eq_zero_iff] at hj
        exact_mod_cast hj.resolve_right hkj
    rwa [← hEq]
  · intro hi
    refine ⟨Pi.single i (k i : ℤ), hi, ?_⟩
    ext j
    simp only [scaleInvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hji : j = i
    · subst hji
      have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk j).ne'
      simp [hkj]
    · simp [Pi.single_eq_of_ne hji]

end IntegralityNormalization

section GroupFactorization

/-- Every factor length in a direct cyclic factorization is positive. -/
lemma isCyclicFactorization_pos {n : ℕ} {G : Type*} [CommGroup G]
    {g : Fin n → G} {k : Fin n → ℕ} (hfac : IsCyclicFactorization g k) :
    ∀ i : Fin n, 0 < k i := by
  obtain ⟨c, _⟩ := hfac.2 1
  intro i
  exact Fin.pos (c i)

/-- Any abelian group admitting a direct cyclic factorization is finite. -/
lemma isCyclicFactorization_finite {n : ℕ} {G : Type*} [CommGroup G]
    {g : Fin n → G} {k : Fin n → ℕ} (hfac : IsCyclicFactorization g k) :
    Finite G :=
  Finite.of_surjective _ hfac.2

/-- In a direct cyclic factorization, a cyclic factor of length `k i ≥ 2` is a subgroup if and
only if `(g i) ^ (k i) = 1`. -/
lemma isSubgroupSet_cyclicSubset_iff {n : ℕ} {G : Type*} [CommGroup G]
    {g : Fin n → G} {k : Fin n → ℕ} (hfac : IsCyclicFactorization g k)
    {i : Fin n} (hk : 2 ≤ k i) :
    IsSubgroupSet (cyclicSubset (g i) (k i)) ↔ g i ^ k i = 1 := by
  constructor
  · rintro ⟨H, hH⟩
    have hgi : g i ∈ H := by
      change g i ∈ (H : Set G)
      rw [hH]
      exact ⟨1, by omega, by simp⟩
    have hpow_mem : g i ^ k i ∈ cyclicSubset (g i) (k i) := by
      rw [← hH]
      exact H.pow_mem hgi (k i)
    obtain ⟨r, hr, hreq⟩ := hpow_mem
    by_cases hr0 : r = 0
    · simpa [hr0] using hreq
    · have hsub : g i ^ (k i - r) = 1 := by
        apply mul_right_cancel (b := g i ^ r)
        rw [← pow_add, Nat.sub_add_cancel (by omega), one_mul, hreq]
      have hpos := isCyclicFactorization_pos hfac
      let c₁ : (j : Fin n) → Fin (k j) := fun j => ⟨0, hpos j⟩
      let c₂ : (j : Fin n) → Fin (k j) := fun j =>
        if h : j = i then h ▸ ⟨k i - r, by omega⟩ else ⟨0, hpos j⟩
      have heq : (∏ j : Fin n, g j ^ (c₁ j : ℕ)) = ∏ j : Fin n, g j ^ (c₂ j : ℕ) := by
        have h1 : (∏ j : Fin n, g j ^ (c₁ j : ℕ)) = 1 := by
          simp [c₁]
        have h2 : (∏ j : Fin n, g j ^ (c₂ j : ℕ)) = g i ^ (k i - r) := by
          rw [Finset.prod_eq_single i]
          · simp [c₂]
          · intro j _ hji
            simp [c₂, hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [h1, h2, hsub]
      have hc := hfac.1 heq
      have hci := congr_fun hc i
      simp [c₁, c₂] at hci
      omega
  · intro hpow
    refine ⟨{
      carrier := cyclicSubset (g i) (k i)
      one_mem' := ⟨0, by omega, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨(a + b) % k i, Nat.mod_lt _ (by omega), ?_⟩
        rw [← pow_add]
        nth_rw 1 [← Nat.div_add_mod (a + b) (k i)]
        rw [pow_add, pow_mul, hpow, one_pow, one_mul]
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        by_cases ha0 : a = 0
        · subst ha0; exact ⟨0, by omega, by simp⟩
        · refine ⟨k i - a, by omega, ?_⟩
          exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, Nat.add_sub_cancel' (by omega), hpow])
    }, rfl⟩

/-- A direct cyclic factorization has no subgroup factor if and only if every factor satisfies
`k i ≥ 2` and `(g i) ^ (k i) ≠ 1`. -/
lemma hasNoSubgroupFactor_iff {n : ℕ} {G : Type*} [CommGroup G]
    {g : Fin n → G} {k : Fin n → ℕ} (hfac : IsCyclicFactorization g k) :
    HasNoSubgroupFactor g k ↔ ∀ i : Fin n, 2 ≤ k i ∧ g i ^ k i ≠ 1 := by
  constructor
  · intro h i
    have hpos : 0 < k i := isCyclicFactorization_pos hfac i
    have hge2 : 2 ≤ k i := by
      by_contra hlt
      have hk1 : k i = 1 := by omega
      apply h i
      refine ⟨⊥, ?_⟩
      ext x
      simp [cyclicSubset, hk1]
    exact ⟨hge2, fun heq => h i ((isSubgroupSet_cyclicSubset_iff hfac hge2).2 heq)⟩
  · intro h i
    obtain ⟨hge2, hne⟩ := h i
    rw [isSubgroupSet_cyclicSubset_iff hfac hge2]
    exact hne

/-- From a discrete box tiling `L_Z ≤ ℤ^n` with box lengths `k`, the quotient group
`G = Multiplicative ((Fin n → ℤ) ⧸ L_Z)` admits a direct cyclic factorization by the images
of the standard basis vectors; if `2 ≤ k i` and `k i • e_i ∉ L_Z` for all `i`, it has no
subgroup factor. -/
lemma discreteBoxTiling_to_cyclicFactorization {n : ℕ} {k : Fin n → ℕ}
    (_hk : ∀ i : Fin n, 0 < k i) {L_Z : AddSubgroup (Fin n → ℤ)}
    (htile : IsDiscreteBoxTiling k L_Z) :
    IsCyclicFactorization
      (fun i : Fin n =>
        Multiplicative.ofAdd (QuotientAddGroup.mk' L_Z (Pi.single i (1 : ℤ)))) k ∧
      (HasNoSubgroupFactor
        (fun i : Fin n =>
          Multiplicative.ofAdd (QuotientAddGroup.mk' L_Z (Pi.single i (1 : ℤ)))) k ↔
        ∀ i : Fin n, 2 ≤ k i ∧ Pi.single i (k i : ℤ) ∉ L_Z) := by
  let G := Multiplicative ((Fin n → ℤ) ⧸ L_Z)
  let g : Fin n → G := fun i =>
    Multiplicative.ofAdd (QuotientAddGroup.mk' L_Z (Pi.single i (1 : ℤ)))
  change IsCyclicFactorization g k ∧
    (HasNoSubgroupFactor g k ↔ ∀ i : Fin n, 2 ≤ k i ∧ Pi.single i (k i : ℤ) ∉ L_Z)
  have hpow : ∀ (i : Fin n) (m : ℕ),
      g i ^ m = Multiplicative.ofAdd (QuotientAddGroup.mk (Pi.single i (m : ℤ))) := by
    intro i m
    change (Multiplicative.ofAdd (QuotientAddGroup.mk' L_Z (Pi.single i (1 : ℤ)))) ^ m =
      Multiplicative.ofAdd (QuotientAddGroup.mk' L_Z (Pi.single i (m : ℤ)))
    rw [← ofAdd_nsmul, ← map_nsmul]
    congr 2
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hprod : ∀ c : (i : Fin n) → Fin (k i),
      (∏ i : Fin n, g i ^ (c i : ℕ)) =
        Multiplicative.ofAdd (QuotientAddGroup.mk (fun i => ((c i : ℕ) : ℤ))) := by
    intro c
    simp_rw [hpow]
    change (∏ i : Fin n,
        Multiplicative.ofAdd (QuotientAddGroup.mk' L_Z (Pi.single i ((c i : ℕ) : ℤ)))) =
      Multiplicative.ofAdd (QuotientAddGroup.mk' L_Z (fun i => ((c i : ℕ) : ℤ)))
    rw [← ofAdd_sum, ← map_sum]
    congr 2
    ext j
    simp
  have hfac : IsCyclicFactorization g k := by
    constructor
    · intro c₁ c₂ heq
      dsimp only at heq
      rw [hprod, hprod] at heq
      have hq : (QuotientAddGroup.mk (fun i => ((c₁ i : ℕ) : ℤ)) : (Fin n → ℤ) ⧸ L_Z) =
          QuotientAddGroup.mk (fun i => ((c₂ i : ℕ) : ℤ)) :=
        Multiplicative.ofAdd.injective heq
      have hmem : (fun i => ((c₁ i : ℕ) : ℤ)) - (fun i => ((c₂ i : ℕ) : ℤ)) ∈ L_Z := by
        have h' := QuotientAddGroup.eq.mp hq
        have h'' := L_Z.neg_mem h'
        simpa [sub_eq_add_neg, add_comm] using h''
      obtain ⟨w, hw, huniq⟩ := htile (fun i => ((c₁ i : ℕ) : ℤ))
      have h0 : (0 : Fin n → ℤ) = w := huniq 0 ⟨L_Z.zero_mem, fun i => by
        simp only [Pi.zero_apply, sub_zero]
        exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (c₁ i).isLt⟩⟩
      have hd : (fun i => ((c₁ i : ℕ) : ℤ)) - (fun i => ((c₂ i : ℕ) : ℤ)) = w :=
        huniq _ ⟨hmem, fun i => by
          simp only [Pi.sub_apply, sub_sub_cancel]
          exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (c₂ i).isLt⟩⟩
      have hdiff : (fun i => ((c₁ i : ℕ) : ℤ)) - (fun i => ((c₂ i : ℕ) : ℤ)) = 0 := hd.trans h0.symm
      funext i
      have hi : ((c₁ i : ℕ) : ℤ) - ((c₂ i : ℕ) : ℤ) = 0 := congr_fun hdiff i
      exact Fin.ext (by omega)
    · intro x
      obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
      obtain ⟨w, ⟨hw, hb⟩, _⟩ := htile z
      let c : (i : Fin n) → Fin (k i) := fun i => ⟨(z i - w i).toNat, by have := hb i; omega⟩
      refine ⟨c, ?_⟩
      dsimp only
      rw [hprod c]
      have hsub : (fun i => ((c i : ℕ) : ℤ)) = z - w := by
        ext i
        have := (hb i).1
        simp only [c, Pi.sub_apply]
        omega
      rw [hsub]
      have hq : (QuotientAddGroup.mk (z - w) : (Fin n → ℤ) ⧸ L_Z) = QuotientAddGroup.mk z := by
        rw [QuotientAddGroup.eq]
        simpa [sub_eq_add_neg, add_comm, add_left_comm] using hw
      rw [hq, hz]
      rfl
  refine ⟨hfac, ?_⟩
  rw [hasNoSubgroupFactor_iff hfac]
  refine forall_congr' fun i => and_congr_right fun _ => ?_
  rw [hpow i (k i)]
  have h1 : (1 : G) = Multiplicative.ofAdd (QuotientAddGroup.mk (0 : Fin n → ℤ)) := rfl
  rw [h1, not_iff_not]
  constructor
  · intro h
    have hq : (QuotientAddGroup.mk (Pi.single i (k i : ℤ)) : (Fin n → ℤ) ⧸ L_Z) =
        QuotientAddGroup.mk 0 :=
      Multiplicative.ofAdd.injective h
    have hmem := QuotientAddGroup.eq.mp hq
    simpa using L_Z.neg_mem hmem
  · intro h
    congr 1
    rw [QuotientAddGroup.eq]
    simpa using L_Z.neg_mem h

/-- From a direct cyclic factorization `(g, k)` of an abelian group `G`, the kernel
`zpowProdKer g ≤ ℤ^n` is a discrete box tiling of `ℤ^n` with box lengths `k`, and having no
subgroup factor implies `k i • e_i ∉ zpowProdKer g` for all `i`. -/
lemma cyclicFactorization_to_discreteBoxTiling {n : ℕ} {G : Type*} [CommGroup G]
    {g : Fin n → G} {k : Fin n → ℕ} (hfac : IsCyclicFactorization g k) :
    IsDiscreteBoxTiling k (zpowProdKer g) ∧
      (HasNoSubgroupFactor g k → ∀ i : Fin n, Pi.single i (k i : ℤ) ∉ zpowProdKer g) := by
  constructor
  · intro z
    obtain ⟨c, hc⟩ := hfac.2 (∏ i : Fin n, g i ^ z i)
    dsimp only at hc
    refine ⟨fun i => z i - ((c i : ℕ) : ℤ), ⟨?_, ?_⟩, ?_⟩
    · change ∏ i : Fin n, g i ^ (z i - ((c i : ℕ) : ℤ)) = 1
      simp_rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib]
      rw [hc, mul_inv_cancel]
    · intro i
      simp only [sub_sub_cancel]
      exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (c i).isLt⟩
    · rintro w' ⟨hw', hb'⟩
      let c' : (i : Fin n) → Fin (k i) := fun i => ⟨(z i - w' i).toNat, by have := hb' i; omega⟩
      have hc' : ∀ i : Fin n, ((c' i : ℕ) : ℤ) = z i - w' i := fun i => by
        have := (hb' i).1
        simp only [c']
        omega
      have heq : (∏ i : Fin n, g i ^ (c' i : ℕ)) = ∏ i : Fin n, g i ^ (c i : ℕ) := by
        rw [hc]
        have h1 : (∏ i : Fin n, g i ^ (c' i : ℕ)) = ∏ i : Fin n, g i ^ (z i - w' i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← zpow_natCast, hc' i]
        rw [h1]
        have hw'1 : ∏ i : Fin n, g i ^ w' i = 1 := hw'
        simp_rw [sub_eq_add_neg, zpow_add, zpow_neg, Finset.prod_mul_distrib,
          Finset.prod_inv_distrib]
        rw [hw'1, inv_one, mul_one]
      have hcc : c' = c := hfac.1 heq
      ext i
      have hi : ((c' i : ℕ) : ℤ) = ((c i : ℕ) : ℤ) := by rw [hcc]
      rw [hc' i] at hi
      omega
  · intro hno i hmem
    have hne : g i ^ k i ≠ 1 := ((hasNoSubgroupFactor_iff hfac).mp hno i).2
    have hprod : ∏ j : Fin n, g j ^ ((Pi.single i (k i : ℤ) : Fin n → ℤ) j) = 1 := hmem
    rw [Finset.prod_eq_single i] at hprod
    · simp only [Pi.single_eq_same, zpow_natCast] at hprod
      exact hne hprod
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Rational Keller-Hajós equivalence: `ℝ^n` admits a rational facet-twin-free lattice cube
tiling if and only if some finite abelian group admits a direct factorization into `n` cyclic
subsets containing no subgroup factor. -/
theorem rational_facetTwinFree_tiling_iff_cyclicFactorization (n : ℕ) :
    (∃ L : AddSubgroup (Fin n → ℝ),
      IsLatticeCubeTiling L ∧ IsFacetTwinFree L ∧ IsRationalLattice L) ↔
    (∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (g : Fin n → G) (k : Fin n → ℕ),
      IsCyclicFactorization g k ∧ HasNoSubgroupFactor g k) := by
  have hscale_inj : ∀ {k : Fin n → ℕ}, (∀ i, 0 < k i) → Function.Injective (scaleInvHom k) := by
    intro k hk x y hxy
    ext i
    have hki : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk i).ne'
    have hi : (x i : ℝ) / (k i : ℝ) = (y i : ℝ) / (k i : ℝ) := congr_fun hxy i
    exact_mod_cast (div_left_inj₀ hki).mp hi
  have hscale_single : ∀ {k : Fin n → ℕ}, (∀ i, 0 < k i) → ∀ i : Fin n,
      scaleInvHom k (Pi.single i (k i : ℤ)) = Pi.single i (1 : ℝ) := by
    intro k hk i
    ext j
    simp only [scaleInvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hji : j = i
    · subst hji
      have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk j).ne'
      simp [hkj]
    · simp [Pi.single_eq_of_ne hji]
  constructor
  · rintro ⟨L, hL, hftf, hrat⟩
    classical
    let S : Set (Fin n → ℝ) := {v : Fin n → ℝ | v ∈ L ∧ ∀ i : Fin n, |v i| ≤ 1}
    have hS : S.Finite :=
      finite_bounded_of_packing (fun v hv hs => isLatticeCubeTiling_packing hL hv hs) 1
    let den : (Fin n → ℝ) → Fin n → ℕ := fun v i =>
      if hv : v ∈ L then (hrat v hv i).choose.den else 1
    let M : ℕ := 2 * ∏ v ∈ hS.toFinset, ∏ i : Fin n, den v i
    have hprod_pos : 0 < ∏ v ∈ hS.toFinset, ∏ i : Fin n, den v i := by
      refine Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => ?_
      dsimp only [den]
      split_ifs with hv
      · exact (hrat v hv i).choose.den_pos
      · exact zero_lt_one
    have hM2 : 2 ≤ M := by omega
    have hM0 : 0 < M := by omega
    let H : AddSubgroup (Fin n → ℝ) :=
      { carrier := {v | ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = (M : ℝ) * v i}
        zero_mem' := fun i => ⟨0, by simp⟩
        add_mem' := fun {x y} hx hy i => by
          obtain ⟨a, ha⟩ := hx i
          obtain ⟨b, hb⟩ := hy i
          exact ⟨a + b, by push_cast; rw [Pi.add_apply, mul_add, ha, hb]⟩
        neg_mem' := fun {x} hx i => by
          obtain ⟨a, ha⟩ := hx i
          exact ⟨-a, by push_cast; rw [Pi.neg_apply, mul_neg, ha]⟩ }
    have hLH : L ≤ H := by
      rw [← isLatticeCubeTiling_generated_by_neighbors hL, AddSubgroup.closure_le]
      intro v hv i
      have hvS : v ∈ hS.toFinset := hS.mem_toFinset.mpr hv
      set q := (hrat v hv.1 i).choose
      have hq : (q : ℝ) = v i := (hrat v hv.1 i).choose_spec
      have hden : den v i = q.den := dite_eq_left hv.1
      have hdvd : q.den ∣ M := by
        rw [← hden]
        exact dvd_mul_of_dvd_right
          (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
            (Finset.dvd_prod_of_mem _ hvS)) 2
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨q.num * c, ?_⟩
      have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [← hq, Rat.cast_def, hc]
      push_cast
      field_simp
    let k : Fin n → ℕ := fun _ => M
    have hk : ∀ i : Fin n, 0 < k i := fun _ => hM0
    let L_Z : AddSubgroup (Fin n → ℤ) := L.comap (scaleInvHom k)
    have htile : IsDiscreteBoxTiling k L_Z := by
      intro z
      obtain ⟨v, ⟨hvL, hvu⟩, hvuniq⟩ := hL (scaleInvHom k z)
      let w : Fin n → ℤ := fun i => (hLH hvL i).choose
      have hwk : scaleInvHom k w = v := by
        ext i
        simp only [scaleInvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, k, w]
        rw [(hLH hvL i).choose_spec, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM0.ne')]
      have hwL : w ∈ L_Z := by
        change scaleInvHom k w ∈ L
        rw [hwk]
        exact hvL
      refine ⟨w, ⟨hwL, fun i => ?_⟩, ?_⟩
      · have hki : (0 : ℝ) < (k i : ℝ) := Nat.cast_pos.mpr (hk i)
        have h1 := (hvu i).1
        have h2 := (hvu i).2
        rw [← hwk] at h1 h2
        simp only [Pi.sub_apply, scaleInvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
        rw [← sub_div] at h1 h2
        have h1' : (0 : ℝ) ≤ (z i : ℝ) - (w i : ℝ) := (div_nonneg_iff.mp h1).resolve_right
          (fun h => not_le_of_gt hki h.2) |>.1
        have h2' : (z i : ℝ) - (w i : ℝ) < (k i : ℝ) := by
          rwa [div_lt_one hki] at h2
        exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
      · rintro w' ⟨hw'L, hw'b⟩
        have hvu' : scaleInvHom k z - scaleInvHom k w' ∈ unitCube n := by
          intro i
          have hki : (0 : ℝ) < (k i : ℝ) := Nat.cast_pos.mpr (hk i)
          simp only [Pi.sub_apply, scaleInvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [← sub_div]
          have h1 : (0 : ℝ) ≤ (z i : ℝ) - (w' i : ℝ) := by exact_mod_cast (hw'b i).1
          have h2 : (z i : ℝ) - (w' i : ℝ) < (k i : ℝ) := by exact_mod_cast (hw'b i).2
          exact ⟨div_nonneg h1 hki.le, (div_lt_one hki).mpr h2⟩
        have heq : scaleInvHom k w' = v := hvuniq (scaleInvHom k w') ⟨hw'L, hvu'⟩
        exact hscale_inj hk (heq.trans hwk.symm)
    obtain ⟨hfac, hnf_iff⟩ := discreteBoxTiling_to_cyclicFactorization hk htile
    have hnf : HasNoSubgroupFactor
        (fun i : Fin n =>
          Multiplicative.ofAdd (QuotientAddGroup.mk' L_Z (Pi.single i (1 : ℤ)))) k := by
      rw [hnf_iff]
      intro i
      refine ⟨hM2, fun hmem => hftf i ?_⟩
      change scaleInvHom k (Pi.single i (k i : ℤ)) ∈ L at hmem
      rwa [hscale_single hk i] at hmem
    exact ⟨Multiplicative ((Fin n → ℤ) ⧸ L_Z), inferInstance,
      isCyclicFactorization_finite hfac, _, k, hfac, hnf⟩
  · rintro ⟨G, _, _, g, k, hfac, hnf⟩
    have hk : ∀ i : Fin n, 0 < k i := isCyclicFactorization_pos hfac
    obtain ⟨htile, hnotmem⟩ := cyclicFactorization_to_discreteBoxTiling hfac
    refine ⟨(zpowProdKer g).map (scaleInvHom k), ?_, ?_, ?_⟩
    · intro x
      let z : Fin n → ℤ := fun i => ⌊(k i : ℝ) * x i⌋
      obtain ⟨w, ⟨hwL, hwb⟩, hwuniq⟩ := htile z
      refine ⟨scaleInvHom k w, ⟨⟨w, hwL, rfl⟩, fun i => ?_⟩, ?_⟩
      · have hki : (0 : ℝ) < (k i : ℝ) := Nat.cast_pos.mpr (hk i)
        have hfl1 : (z i : ℝ) ≤ (k i : ℝ) * x i := Int.floor_le _
        have hfl2 : (k i : ℝ) * x i < (z i : ℝ) + 1 := Int.lt_floor_add_one _
        have hb1 : (w i : ℝ) ≤ (z i : ℝ) := Int.cast_le.mpr (by have := (hwb i).1; omega)
        have hb2 : (z i : ℝ) + 1 ≤ (w i : ℝ) + (k i : ℝ) := by
          have h : z i + 1 ≤ w i + (k i : ℤ) := by have := (hwb i).2; omega
          have h' : ((z i + 1 : ℤ) : ℝ) ≤ ((w i + (k i : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h
          simpa using h'
        simp only [Pi.sub_apply, scaleInvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hrew : x i - (w i : ℝ) / (k i : ℝ) = ((k i : ℝ) * x i - (w i : ℝ)) / (k i : ℝ) := by
          field_simp
        rw [hrew]
        exact ⟨div_nonneg (by linarith) hki.le, (div_lt_one hki).mpr (by linarith)⟩
      · rintro v ⟨⟨w', hw'L, rfl⟩, hvu⟩
        have hw'eq : w' = w := hwuniq w' ⟨hw'L, fun i => by
          have hki : (0 : ℝ) < (k i : ℝ) := Nat.cast_pos.mpr (hk i)
          have h1 := (hvu i).1
          have h2 := (hvu i).2
          simp only [Pi.sub_apply, scaleInvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
          have hrew : x i - (w' i : ℝ) / (k i : ℝ) =
              ((k i : ℝ) * x i - (w' i : ℝ)) / (k i : ℝ) := by
            field_simp
          rw [hrew] at h1 h2
          have h1' : (0 : ℝ) ≤ (k i : ℝ) * x i - (w' i : ℝ) :=
            (div_nonneg_iff.mp h1).resolve_right (fun h => not_le_of_gt hki h.2) |>.1
          have h2' : (k i : ℝ) * x i - (w' i : ℝ) < (k i : ℝ) := (div_lt_one hki).mp h2
          have hzw1 : w' i ≤ z i := Int.le_floor.mpr (by linarith)
          have hzw2 : (z i : ℝ) < ((w' i + (k i : ℤ) : ℤ) : ℝ) := by
            push_cast
            linarith [Int.floor_le ((k i : ℝ) * x i)]
          have hzw2' : z i < w' i + (k i : ℤ) := Int.cast_lt.mp hzw2
          omega⟩
        rw [hw'eq]
    · intro i ⟨w, hwL, hweq⟩
      have hw : w = Pi.single i (k i : ℤ) :=
        hscale_inj hk (hweq.trans (hscale_single hk i).symm)
      rw [hw] at hwL
      exact hnotmem hnf i hwL
    · rintro v ⟨w, _, rfl⟩ i
      exact ⟨(w i : ℚ) / (k i : ℚ), by simp [scaleInvHom]⟩

/-- The Keller-Hajós equivalence: `ℝ^n` admits a facet-twin-free lattice cube tiling if and
only if some finite abelian group admits a direct factorization into `n` cyclic subsets
`C_i = {1, g_i, ..., g_i^{k_i - 1}}` containing no subgroup factor. -/
theorem facetTwinFree_latticeCubeTiling_iff_cyclicFactorization (n : ℕ) :
    (∃ L : AddSubgroup (Fin n → ℝ), IsLatticeCubeTiling L ∧ IsFacetTwinFree L) ↔
    (∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (g : Fin n → G) (k : Fin n → ℕ),
      IsCyclicFactorization g k ∧ HasNoSubgroupFactor g k) := by
  rw [← rational_facetTwinFree_tiling_iff_cyclicFactorization n]
  constructor
  · rintro ⟨L, hL, hftf⟩
    exact exists_rational_tiling_of_tiling hL hftf
  · rintro ⟨L, hL, hftf, _⟩
    exact ⟨L, hL, hftf⟩

end GroupFactorization

end PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization
