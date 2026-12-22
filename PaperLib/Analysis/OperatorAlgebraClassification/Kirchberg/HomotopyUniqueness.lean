module

public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.ApproxUnitaryEquiv

/-!
# Stage 2: Homotopy Uniqueness for Kirchberg Algebras

This module proves Stage 2 of the Kirchberg--Phillips homotopy uniqueness theorem:
1. Piecewise corner-unitary path gluing (`glueCornerPath`) using `O₂`-commutant paths
   (`exists_o2CommutantPath`) and its continuity, corner-unitary properties, and conjugation
   formula.
2. **Stage 2 (`hasBasicHomotopyPath_of_isKirchbergAlgebra`)**: every pointwise continuous
   homotopy `H : I → (A →⋆ₐ[ℂ] B)` between unital Kirchberg algebras can be uniformly tracked on
   any finite set `F ⊆ A` within `ε > 0` by a continuous unitary path `u : I → unitary B` with
   `u 0 = 1`.
3. **Homotopy Uniqueness (`strongAsympUnitaryEquiv_of_homotopic`)**: any two homotopic unital
   `*`-homomorphisms between unital Kirchberg algebras are strongly asymptotically unitarily
   equivalent.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra unitInterval BigOperators

namespace CStarAlgebra.Kirchberg

section CornerPathGluing

variable {E : Type*} [CStarAlgebra E]

/-- If `γ` is a unitary fixing `1 - q` and `y` is a unitary commuting with a projection `q`, then
`u = γ * y * q` is a corner unitary in `q E q`. -/
lemma corner_unitary_mul_comm {q : E} (hq_sa : star q = q) (hq_sq : q * q = q)
    (γ y : unitary E)
    (hγ_fix : (γ : E) * (1 - q) = 1 - q ∧ (1 - q) * (γ : E) = 1 - q)
    (hy_q : Commute (y : E) q) :
    let u : E := (γ : E) * (y : E) * q
    q * u = u ∧ u * q = u ∧ star u * u = q ∧ u * star u = q := by
  have hγ_q : (γ : E) * q = q * (γ : E) := by
    have h1 : (γ : E) * q = (γ : E) - (1 - q) := by
      have := hγ_fix.1; rw [mul_sub, mul_one] at this
      exact eq_sub_of_add_eq (by rw [← this]; abel)
    have h2 : q * (γ : E) = (γ : E) - (1 - q) := by
      have := hγ_fix.2; rw [sub_mul, one_mul] at this
      exact eq_sub_of_add_eq (by rw [← this]; abel)
    rw [h1, h2]
  intro u
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [u]
    calc q * ((γ : E) * (y : E) * q) = (q * (γ : E)) * (y : E) * q := by simp only [mul_assoc]
      _ = (γ : E) * (q * (y : E)) * q := by rw [← hγ_q]; simp only [mul_assoc]
      _ = (γ : E) * (y : E) * (q * q) := by rw [← hy_q.eq]; simp only [mul_assoc]
      _ = (γ : E) * (y : E) * q := by rw [hq_sq]
  · dsimp only [u]; rw [mul_assoc, hq_sq]
  · dsimp only [u]; rw [star_mul, star_mul, hq_sa]
    calc q * (star (y : E) * star (γ : E)) * ((γ : E) * (y : E) * q)
        = q * star (y : E) * (star (γ : E) * (γ : E)) * (y : E) * q := by simp only [mul_assoc]
      _ = q * (star (y : E) * (y : E)) * q := by rw [γ.property.1, mul_one]; simp only [mul_assoc]
      _ = q := by rw [y.property.1, mul_one, hq_sq]
  · dsimp only [u]; rw [star_mul, star_mul, hq_sa]
    calc (γ : E) * (y : E) * q * (q * (star (y : E) * star (γ : E)))
        = (γ : E) * (y : E) * (q * q) * star (y : E) * star (γ : E) := by simp only [mul_assoc]
      _ = (γ : E) * ((y : E) * q) * star (y : E) * star (γ : E) := by
          rw [hq_sq]; simp only [mul_assoc]
      _ = (γ : E) * q * ((y : E) * star (y : E)) * star (γ : E) := by
          rw [hy_q.eq]; simp only [mul_assoc]
      _ = q * ((γ : E) * star (γ : E)) := by rw [y.property.2, mul_one, hγ_q, mul_assoc]
      _ = q := by rw [γ.property.2, mul_one]

/-- Conjugating `z * q` by `(γ * y) * q` equals `(γ * y) * z * star (γ * y) * q` whenever `γ`
fixes `1 - q` and both `y` and `z` commute with `q`. -/
lemma corner_unitary_conj_eq {q : E} (hq_sa : star q = q) (hq_sq : q * q = q)
    (γ y : unitary E)
    (hγ_fix : (γ : E) * (1 - q) = 1 - q ∧ (1 - q) * (γ : E) = 1 - q)
    (hy_q : Commute (y : E) q) {z : E} (hQz : Commute q z) :
    ((γ : E) * (y : E) * q) * (z * q) * star ((γ : E) * (y : E) * q) =
      (((γ * y : unitary E) : E) * z * star ((γ * y : unitary E) : E)) * q := by
  have hγ_q : (γ : E) * q = q * (γ : E) := by
    have h1 : (γ : E) * q = (γ : E) - (1 - q) := by
      have := hγ_fix.1; rw [mul_sub, mul_one] at this
      exact eq_sub_of_add_eq (by rw [← this]; abel)
    have h2 : q * (γ : E) = (γ : E) - (1 - q) := by
      have := hγ_fix.2; rw [sub_mul, one_mul] at this
      exact eq_sub_of_add_eq (by rw [← this]; abel)
    rw [h1, h2]
  let gU : unitary E := γ * y
  have hg_q : (gU : E) * q = q * (gU : E) := by
    dsimp only [gU]; simp only [Submonoid.coe_mul]
    rw [mul_assoc, hy_q.eq, ← mul_assoc, hγ_q, mul_assoc]
  have hsg_q : star (gU : E) * q = q * star (gU : E) := by
    have := congrArg star hg_q; simpa [star_mul, hq_sa] using this.symm
  change ((gU : E) * q) * (z * q) * star ((gU : E) * q) = ((gU : E) * z * star (gU : E)) * q
  rw [star_mul, hq_sa]
  calc (gU : E) * q * (z * q) * (q * star (gU : E))
      = (gU : E) * (q * z) * (q * q) * star (gU : E) := by simp only [mul_assoc]
    _ = (gU : E) * (z * q) * q * star (gU : E) := by rw [hQz.eq, hq_sq]
    _ = (gU : E) * z * (q * q) * star (gU : E) := by simp only [mul_assoc]
    _ = (gU : E) * z * (q * star (gU : E)) := by rw [hq_sq, mul_assoc]
    _ = ((gU : E) * z * star (gU : E)) * q := by rw [← hsg_q]; simp only [mul_assoc]

/-- Piecewise corner-unitary path on `I` gluing `N` corner paths `s ↦ γ m s * Y m.castSucc * q`
across the uniform grid `[m/N, (m+1)/N]`. -/
def glueCornerPath {N : ℕ} (hN : 0 < N) (q : E) (Y : Fin (N + 1) → unitary E)
    (γ : Fin N → I → unitary E) (t : I) : E :=
  if (t : ℝ) = 1 then (Y ⟨N, Nat.lt_succ_self N⟩ : E) * q
  else
    let m : ℕ := min (N - 1) (Nat.floor ((N : ℝ) * (t : ℝ)))
    let hm : m < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)
    let mFin : Fin N := ⟨m, hm⟩
    let s : I := clampUnit ((N : ℝ) * (t : ℝ) - (m : ℝ))
    (γ mFin s : E) * (Y mFin.castSucc : E) * q

lemma glueCornerPath_eq_on {N : ℕ} (hN : 0 < N) {q : E} (hq_sq : q * q = q)
    {Y : Fin (N + 1) → unitary E} {γ : Fin N → I → unitary E}
    (hY_q : ∀ k, Commute q (Y k : E))
    (hγ0 : ∀ k, γ k 0 = 1)
    (hγ1 : ∀ k, (γ k 1 : E) = (1 - q) + ((Y k.succ * star (Y k.castSucc) : unitary E) : E) * q)
    (m : Fin N) {t : I}
    (ht1 : (m.val : ℝ) ≤ (N : ℝ) * (t : ℝ)) (ht2 : (N : ℝ) * (t : ℝ) ≤ (m.val : ℝ) + 1) :
    glueCornerPath hN q Y γ t =
      (γ m (clampUnit ((N : ℝ) * (t : ℝ) - (m.val : ℝ))) : E) * (Y m.castSucc : E) * q := by
  have hNt_nn : 0 ≤ (N : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg N) t.property.1
  have hmatch : ∀ k : Fin N,
      (γ k 1 : E) * (Y k.castSucc : E) * q = (Y k.succ : E) * q := fun k ↦ by
    rw [hγ1 k]
    have h1q : (1 - q) * (Y k.castSucc : E) * q = 0 := by
      calc (1 - q) * (Y k.castSucc : E) * q
          = (1 - q) * (q * (Y k.castSucc : E)) := by rw [mul_assoc, (hY_q k.castSucc).eq]
        _ = ((1 - q) * q) * (Y k.castSucc : E) := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hq_sq, sub_self, zero_mul]
    have hq2 : q * (Y k.castSucc : E) * q = (Y k.castSucc : E) * q := by
      calc q * (Y k.castSucc : E) * q = (Y k.castSucc : E) * (q * q) := by
            rw [(hY_q k.castSucc).eq, mul_assoc]
        _ = (Y k.castSucc : E) * q := by rw [hq_sq]
    have hzy : ((Y k.succ * star (Y k.castSucc) : unitary E) : E) * (Y k.castSucc : E) =
        (Y k.succ : E) := by
      simp only [Submonoid.coe_mul, Unitary.coe_star]
      rw [mul_assoc, (Y k.castSucc).property.1, mul_one]
    calc ((1 - q) + ((Y k.succ * star (Y k.castSucc) : unitary E) : E) * q) *
            (Y k.castSucc : E) * q
        = (1 - q) * (Y k.castSucc : E) * q +
            ((Y k.succ * star (Y k.castSucc) : unitary E) : E) * (q * (Y k.castSucc : E) * q) := by
          noncomm_ring
      _ = ((Y k.succ * star (Y k.castSucc) : unitary E) : E) * (Y k.castSucc : E) * q := by
          rw [h1q, zero_add, hq2, mul_assoc]
      _ = (Y k.succ : E) * q := by rw [hzy]
  by_cases h1 : (t : ℝ) = 1
  · have hmN : m.val + 1 = N := by
      have hle : (N : ℝ) ≤ (m.val : ℝ) + 1 := by simpa [h1] using ht2
      have hle' : N ≤ m.val + 1 := by exact_mod_cast hle
      omega
    have hNm : (N : ℝ) = (m.val : ℝ) + 1 := by exact_mod_cast hmN.symm
    have hcl : clampUnit ((N : ℝ) * 1 - (m.val : ℝ)) = 1 :=
      clampUnit_of_one_le (by rw [mul_one, hNm]; linarith)
    dsimp only [glueCornerPath]
    simp only [h1, ↓reduceIte]
    rw [hcl, hmatch m]
    have hfin : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = m.succ := Fin.ext hmN.symm
    rw [hfin]
  · dsimp only [glueCornerPath]
    simp only [h1, ↓reduceIte]
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
    by_cases hlt : (N : ℝ) * (t : ℝ) < (m.val : ℝ) + 1
    · have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = m.val := (Nat.floor_eq_iff hNt_nn).mpr ⟨ht1, hlt⟩
      have hmin : min (N - 1) (Nat.floor ((N : ℝ) * (t : ℝ))) = m.val := by
        rw [hfl]; exact min_eq_right (Nat.le_sub_one_of_lt m.isLt)
      simp only [hmin, Fin.eta]
    · have heq : (N : ℝ) * (t : ℝ) = ((m.val + 1 : ℕ) : ℝ) := by
        push_cast; exact le_antisymm ht2 (le_of_not_gt hlt)
      have hm1_lt : m.val + 1 < N := by
        have hltN : ((m.val + 1 : ℕ) : ℝ) < (N : ℝ) := by
          rw [← heq]; exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hN) ht_lt
        exact_mod_cast hltN
      have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = m.val + 1 := by rw [heq, Nat.floor_natCast]
      have hmin : min (N - 1) (Nat.floor ((N : ℝ) * (t : ℝ))) = m.val + 1 := by
        rw [hfl]; exact min_eq_right (Nat.le_sub_one_of_lt hm1_lt)
      have hcl0 : clampUnit ((N : ℝ) * (t : ℝ) - ((m.val + 1 : ℕ) : ℝ)) = 0 := by
        rw [heq, sub_self]; exact clampUnit_of_le_zero le_rfl
      have hcl1 : clampUnit ((N : ℝ) * (t : ℝ) - (m.val : ℝ)) = 1 := by
        apply clampUnit_of_one_le; rw [heq]; push_cast; linarith
      simp only [hmin]
      rw [hcl0, hcl1, hγ0, hmatch m]
      simp only [OneMemClass.coe_one, one_mul]
      rfl

lemma continuous_glueCornerPath {N : ℕ} (hN : 0 < N) {q : E} (hq_sq : q * q = q)
    {Y : Fin (N + 1) → unitary E} {γ : Fin N → I → unitary E}
    (hY_q : ∀ k, Commute q (Y k : E))
    (hγ_cont : ∀ k, Continuous (γ k))
    (hγ0 : ∀ k, γ k 0 = 1)
    (hγ1 : ∀ k, (γ k 1 : E) = (1 - q) + ((Y k.succ * star (Y k.castSucc) : unitary E) : E) * q) :
    Continuous (glueCornerPath hN q Y γ) := by
  have hcov : (Set.univ : Set I) =
      ⋃ m : Fin N, {t : I | (m.val : ℝ) ≤ (N : ℝ) * (t : ℝ) ∧
        (N : ℝ) * (t : ℝ) ≤ (m.val : ℝ) + 1} := by
    ext t
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact exists_grid_interval hN t
  rw [← continuousOn_univ, hcov]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun m : Fin N ↦ ?_) (fun m : Fin N ↦ ?_)
  · exact (isClosed_le continuous_const (continuous_const.mul continuous_subtypeVal)).inter
      (isClosed_le (continuous_const.mul continuous_subtypeVal) continuous_const)
  · have hc : Continuous fun t : I ↦
        (γ m (clampUnit ((N : ℝ) * (t : ℝ) - (m.val : ℝ))) : E) * (Y m.castSucc : E) * q :=
      ((continuous_subtypeVal.comp
        ((hγ_cont m).comp
          (continuous_clampUnit.comp
            ((continuous_const.mul continuous_subtypeVal).sub continuous_const)))).mul
        continuous_const).mul continuous_const
    exact hc.continuousOn.congr fun t ht ↦
      glueCornerPath_eq_on hN hq_sq hY_q hγ0 hγ1 m ht.1 ht.2

lemma glueCornerPath_cornerUnitary {N : ℕ} (hN : 0 < N) {q : E}
    (hq_sa : star q = q) (hq_sq : q * q = q)
    {Y : Fin (N + 1) → unitary E} {γ : Fin N → I → unitary E}
    (hY_q : ∀ k, Commute q (Y k : E))
    (hγ0 : ∀ k, γ k 0 = 1)
    (hγ1 : ∀ k, (γ k 1 : E) = (1 - q) + ((Y k.succ * star (Y k.castSucc) : unitary E) : E) * q)
    (hγ_fix : ∀ k (s : I), (γ k s : E) * (1 - q) = 1 - q ∧ (1 - q) * (γ k s : E) = 1 - q)
    (t : I) :
    let u := glueCornerPath hN q Y γ t
    q * u = u ∧ u * q = u ∧ star u * u = q ∧ u * star u = q := by
  obtain ⟨m, hm1, hm2⟩ := exists_grid_interval hN t
  change q * glueCornerPath hN q Y γ t = glueCornerPath hN q Y γ t ∧ _
  rw [glueCornerPath_eq_on hN hq_sq hY_q hγ0 hγ1 m hm1 hm2]
  exact corner_unitary_mul_comm hq_sa hq_sq
    (γ m (clampUnit ((N : ℝ) * (t : ℝ) - (m.val : ℝ)))) (Y m.castSucc)
    (hγ_fix m _) (hY_q m.castSucc).symm

private lemma norm_unitary_prod_comm_three {y1 y2 : unitary E} {x1 x2 x : E} {δ : ℝ}
    (h1 : ‖(y1 : E) * x1 * star (y1 : E) - x‖ < δ)
    (h2 : ‖x1 - x2‖ ≤ δ)
    (h3 : ‖(y2 : E) * x2 * star (y2 : E) - x‖ < δ) :
    ‖((y2 * star y1 : unitary E) : E) * x * star ((y2 * star y1 : unitary E) : E) - x‖ ≤
      3 * δ := by
  have ha : ‖(y2 : E) * (star (y1 : E) * x * (y1 : E)) * star (y2 : E) -
      (y2 : E) * x1 * star (y2 : E)‖ < δ := by
    have hid : (y2 : E) * (star (y1 : E) * x * (y1 : E)) * star (y2 : E) -
          (y2 : E) * x1 * star (y2 : E) =
        (y2 : E) * (star (y1 : E) * x * (y1 : E) - x1) * star (y2 : E) := by noncomm_ring
    rw [hid, norm_unitaryConj, norm_sub_rev, ← norm_unitary_conj_sub y1]
    exact h1
  have hb : ‖(y2 : E) * x1 * star (y2 : E) - (y2 : E) * x2 * star (y2 : E)‖ ≤ δ := by
    have hid : (y2 : E) * x1 * star (y2 : E) - (y2 : E) * x2 * star (y2 : E) =
        (y2 : E) * (x1 - x2) * star (y2 : E) := by noncomm_ring
    rw [hid, norm_unitaryConj]
    exact h2
  have hrew : ((y2 * star y1 : unitary E) : E) * x * star ((y2 * star y1 : unitary E) : E) - x =
      ((y2 : E) * (star (y1 : E) * x * (y1 : E)) * star (y2 : E) -
        (y2 : E) * x1 * star (y2 : E)) +
      ((y2 : E) * x1 * star (y2 : E) - (y2 : E) * x2 * star (y2 : E)) +
      ((y2 : E) * x2 * star (y2 : E) - x) := by
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star]; noncomm_ring
  rw [hrew]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith

private lemma norm_corner_conj_three {γ y : unitary E} {xt xm xj : E} {δ : ℝ}
    (h1 : ‖xt - xm‖ ≤ δ)
    (h2 : ‖(y : E) * xm * star (y : E) - xj‖ < δ)
    (h3 : ‖(γ : E) * xj - xj * (γ : E)‖ ≤ 48 * δ) :
    ‖((γ * y : unitary E) : E) * xt * star ((γ * y : unitary E) : E) - xj‖ ≤ 50 * δ := by
  let gU : unitary E := γ * y
  have hs1 : ‖(gU : E) * xt * star (gU : E) - (gU : E) * xm * star (gU : E)‖ ≤ δ := by
    have hid : (gU : E) * xt * star (gU : E) - (gU : E) * xm * star (gU : E) =
        (gU : E) * (xt - xm) * star (gU : E) := by noncomm_ring
    rw [hid, norm_unitaryConj]; exact h1
  have hs2 : ‖(gU : E) * xm * star (gU : E) - (γ : E) * xj * star (γ : E)‖ < δ := by
    have hid : (gU : E) * xm * star (gU : E) - (γ : E) * xj * star (γ : E) =
        (γ : E) * ((y : E) * xm * star (y : E) - xj) * star (γ : E) := by
      simp only [gU, Submonoid.coe_mul, star_mul]; noncomm_ring
    rw [hid, norm_unitaryConj]; exact h2
  have hs3 : ‖(γ : E) * xj * star (γ : E) - xj‖ ≤ 48 * δ := by
    rw [norm_unitary_conj_comm γ]; exact h3
  have hsplit : (gU : E) * xt * star (gU : E) - xj =
      ((gU : E) * xt * star (gU : E) - (gU : E) * xm * star (gU : E)) +
      ((gU : E) * xm * star (gU : E) - (γ : E) * xj * star (γ : E)) +
      ((γ : E) * xj * star (γ : E) - xj) := by abel
  change ‖(gU : E) * xt * star (gU : E) - xj‖ ≤ 50 * δ
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith

private lemma norm_givens_track_combine {U0 Ut G : unitary E} {x0 xt M0 Mt : E} {δ : ℝ}
    (hδ : 0 < δ)
    (h1 : ‖(U0 : E) * x0 * star (U0 : E) - M0‖ ≤ 50 * δ)
    (h2 : ‖(G : E) * M0 * star (G : E) - Mt‖ ≤ 2 * δ)
    (h3 : ‖(Ut : E) * xt * star (Ut : E) - Mt‖ ≤ 50 * δ) :
    ‖((star Ut * G * U0 : unitary E) : E) * x0 * star ((star Ut * G * U0 : unitary E) : E) -
      xt‖ < 103 * δ := by
  have hrew : ((star Ut * G * U0 : unitary E) : E) * x0 *
        star ((star Ut * G * U0 : unitary E) : E) - xt =
      star (Ut : E) *
        ((G : E) * ((U0 : E) * x0 * star (U0 : E)) * star (G : E) -
          (Ut : E) * xt * star (Ut : E)) * (Ut : E) := by
    have hUtl : star (Ut : E) * (Ut : E) = 1 := Ut.property.1
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star]
    calc star (Ut : E) * (G : E) * (U0 : E) * x0 *
            (star (U0 : E) * (star (G : E) * (Ut : E))) - xt
        = star (Ut : E) * (G : E) * ((U0 : E) * x0 * star (U0 : E)) * star (G : E) * (Ut : E) -
          (star (Ut : E) * (Ut : E)) * xt * (star (Ut : E) * (Ut : E)) := by
            rw [hUtl]; noncomm_ring
      _ = _ := by noncomm_ring
  have hnorm_Ut : ∀ x : E, ‖star (Ut : E) * x * (Ut : E)‖ = ‖x‖ := fun x ↦ by
    simpa [Unitary.coe_star] using norm_unitaryConj (star Ut) x
  rw [hrew, hnorm_Ut]
  have hsplit : (G : E) * ((U0 : E) * x0 * star (U0 : E)) * star (G : E) -
        (Ut : E) * xt * star (Ut : E) =
      (G : E) * ((U0 : E) * x0 * star (U0 : E) - M0) * star (G : E) +
      ((G : E) * M0 * star (G : E) - Mt) +
      (Mt - (Ut : E) * xt * star (Ut : E)) := by noncomm_ring
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt ?_
  rw [norm_unitaryConj G, norm_sub_rev Mt]
  linarith

end CornerPathGluing

section StageTwo

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Stage 2 (`HasBasicHomotopyPath` for Kirchberg Algebras)**:
every pointwise continuous homotopy `H : I → (A →⋆ₐ[ℂ] B)` between unital Kirchberg algebras
can be tracked uniformly on any finite subset `F : Finset A` within `ε > 0` by a continuous
unitary path `u : I → unitary B` with `u 0 = 1`. -/
theorem hasBasicHomotopyPath_of_isKirchbergAlgebra
    (hA : IsKirchbergAlgebra A) (hB : IsKirchbergAlgebra B) :
    HasBasicHomotopyPath A B := by
  intro H hH_cont F ε hε
  let δ : ℝ := ε / 220
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN, hosc⟩ := exists_uniform_grid_osc H hH_cont F hδ
  let grid : Fin (N + 1) → I := fun i ↦
    ⟨(i.val : ℝ) / (N : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg N)⟩
  -- Stage 1 unitaries `y j m : unitary B` conjugating `H (grid m)` to `H (grid j.succ)` within `δ`
  have hy_ex : ∀ (j : Fin N) (m : Fin (N + 1)), ∃ y : unitary B, ∀ a ∈ F,
      ‖(y : B) * H (grid m) a * star (y : B) - H (grid j.succ) a‖ < δ := fun j m ↦
    homotopy_approxUnitaryEquiv hA hB
      (homotopicStarAlgHom_of_path H hH_cont (grid m) (grid j.succ)) F hδ
  choose y hy_spec using hy_ex
  let E := CStarSequenceAlgebra B
  let _ : PartialOrder E := CStarAlgebra.spectralOrder E
  let _ : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  -- Central orthogonal isometries `S₀, S₁ ∈ E` commuting with all of `seqIota B B`
  obtain ⟨S₀, S₁, hS₀, hS₁, hS₀₁, hS_B, _⟩ :=
    exists_ortho_isometries_comm_seqIota_and_fin hB (Fin.elim0 : Fin 0 → E)
  let fr : O2CornerFrame E N := O2CornerFrame.ofTwoIso hN hS₀ hS₁ hS₀₁
  have hcomm_B : ∀ b : B,
      Commute fr.S₀ (seqIota B b) ∧ Commute (star fr.S₀) (seqIota B b) ∧
      Commute fr.S₁ (seqIota B b) ∧ Commute (star fr.S₁) (seqIota B b) := fun b ↦ by
    refine ⟨(hS_B b).1, ?_, (hS_B b).2, ?_⟩
    · change star S₀ * seqIota B b = seqIota B b * star S₀
      have := congrArg star ((hS_B (star b)).1.eq)
      simpa [star_mul, map_star] using this.symm
    · change star S₁ * seqIota B b = seqIota B b * star S₁
      have := congrArg star ((hS_B (star b)).2.eq)
      simpa [star_mul, map_star] using this.symm
  have hcomm_o2j : ∀ (b : B) (j : Fin N),
      Commute (seqIota B b) fr.e₀ ∧
      Commute (fr.Q j) (seqIota B b) ∧
      Commute (fr.t1 j) (seqIota B b) ∧ Commute (star (fr.t1 j)) (seqIota B b) ∧
      Commute (fr.t2 j) (seqIota B b) ∧ Commute (star (fr.t2 j)) (seqIota B b) := by
    intro b j
    obtain ⟨h0, hs0, h1, hs1⟩ := hcomm_B b
    obtain ⟨he, hrest⟩ := fr.hcomm h0 hs0 h1 hs1
    exact ⟨he, (hrest j).2⟩
  -- Embed `y j m` into `unitary E` and build `O₂`-commutant paths `γ j m` for `Zjm`
  let Y : Fin N → Fin (N + 1) → unitary E := fun j m ↦
    ⟨seqIota B (y j m : B),
      Unitary.mem_iff.mpr ⟨by rw [← map_star, ← map_mul, (y j m).property.1, map_one],
        by rw [← map_star, ← map_mul, (y j m).property.2, map_one]⟩⟩
  let Zjm : Fin N → Fin N → unitary E := fun j m ↦ Y j m.succ * star (Y j m.castSucc)
  have hZjm_eq : ∀ j m : Fin N,
      (Zjm j m : E) = seqIota B ((y j m.succ * star (y j m.castSucc) : unitary B) : B) := by
    intro j m; simp [Zjm, Y, map_mul, map_star]
  have hγ_ex : ∀ (j m : Fin N), ∃ γ : I → unitary E,
      Continuous γ ∧ γ 0 = 1 ∧ (γ 1 : E) = (1 - fr.Q j) + (Zjm j m : E) * fr.Q j ∧
      (∀ s : I, (γ s : E) * (1 - fr.Q j) = 1 - fr.Q j ∧
        (1 - fr.Q j) * (γ s : E) = 1 - fr.Q j) ∧
      (∀ x : E, Commute (fr.Q j) x → Commute (fr.t1 j) x → Commute (star (fr.t1 j)) x →
        Commute (fr.t2 j) x → Commute (star (fr.t2 j)) x →
        ∀ s : I, ‖(γ s : E) * x - x * (γ s : E)‖ ≤ 16 * ‖(Zjm j m : E) * x - x * (Zjm j m : E)‖) :=
    fun j m ↦ by
      have hZ_comm := hcomm_o2j ((y j m.succ * star (y j m.castSucc) : unitary B) : B) j
      rw [← hZjm_eq j m] at hZ_comm
      exact exists_o2CommutantPath (fr.hO2 j) (Zjm j m)
        hZ_comm.2.1.symm hZ_comm.2.2.1.symm hZ_comm.2.2.2.1.symm
        hZ_comm.2.2.2.2.1.symm hZ_comm.2.2.2.2.2.symm
  choose γ hγ_cont hγ0 hγ1 hγ_fix hγ_comm using hγ_ex
  -- `Zjm j m` almost commutes with `H (grid j.succ) a` within `3 * δ`
  have hZjm_comm : ∀ (j m : Fin N), ∀ a ∈ F,
      ‖(Zjm j m : E) * seqIota B (H (grid j.succ) a) -
        seqIota B (H (grid j.succ) a) * (Zjm j m : E)‖ ≤ 3 * δ := by
    intro j m a ha
    rw [← norm_unitary_conj_comm (Zjm j m), hZjm_eq j m]
    have hnorm : ‖seqIota B ((y j m.succ * star (y j m.castSucc) : unitary B) : B) *
          seqIota B (H (grid j.succ) a) *
          star (seqIota B ((y j m.succ * star (y j m.castSucc) : unitary B) : B)) -
          seqIota B (H (grid j.succ) a)‖ =
        ‖((y j m.succ * star (y j m.castSucc) : unitary B) : B) * H (grid j.succ) a *
          star ((y j m.succ * star (y j m.castSucc) : unitary B) : B) - H (grid j.succ) a‖ := by
      rw [← map_star, ← map_mul, ← map_mul, ← map_sub, norm_seqIota]
    rw [hnorm]
    refine norm_unitary_prod_comm_three (hy_spec j m.castSucc a ha) ?_ (hy_spec j m.succ a ha)
    apply hosc a ha
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    change |(N : ℝ) * ((m.val : ℝ) / (N : ℝ)) - (N : ℝ) * (((m.val + 1 : ℕ) : ℝ) / (N : ℝ))| ≤ 1
    rw [mul_div_cancel₀ _ hNne, mul_div_cancel₀ _ hNne]
    push_cast; rw [show (m.val : ℝ) - ((m.val : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
  -- Assemble continuous corner-unitary paths `Uj j` and full unitary path `U : I → unitary E`
  let Uj : Fin N → I → E := fun j ↦ glueCornerPath hN (fr.Q j) (Y j) (γ j)
  have hY_q : ∀ (j : Fin N) (k : Fin (N + 1)), Commute (fr.Q j) (Y j k : E) :=
    fun j k ↦ (hcomm_o2j (y j k : B) j).2.1
  have hUj_cont : ∀ j : Fin N, Continuous (Uj j) := fun j ↦
    continuous_glueCornerPath hN (fr.hO2 j).p_mul_p (hY_q j) (hγ_cont j) (hγ0 j) (hγ1 j)
  have hUj_cu : ∀ (j : Fin N) (t : I),
      fr.Q j * Uj j t = Uj j t ∧ Uj j t * fr.Q j = Uj j t ∧
      star (Uj j t) * Uj j t = fr.Q j ∧ Uj j t * star (Uj j t) = fr.Q j := fun j t ↦
    glueCornerPath_cornerUnitary hN (fr.hQ_sa j) (fr.hO2 j).p_mul_p
      (hY_q j) (hγ0 j) (hγ1 j) (hγ_fix j) t
  let U : I → unitary E := fun t ↦
    ⟨fr.e₀ + ∑ j : Fin N, Uj j t,
      sum_cornerUnitaries_mem_unitary fr.he₀_sa fr.he₀_sq fr.hQ_sa fr.hQ_mul fr.heQ fr.hsum_1
        (fun j ↦ hUj_cu j t)⟩
  have hsum_cont : Continuous fun t : I ↦ ∑ j : Fin N, Uj j t := by
    suffices ∀ s : Finset (Fin N), Continuous fun t : I ↦ ∑ j ∈ s, Uj j t from this Finset.univ
    intro s
    refine Finset.induction_on s (by simpa using continuous_const) fun j s hj ih ↦ ?_
    exact ((hUj_cont j).add ih).congr fun t ↦ (Finset.sum_insert hj).symm
  have hU_cont : Continuous U := Continuous.subtype_mk (continuous_const.add hsum_cont) _
  -- Orthogonal direct sum estimate `≤ 50 * δ` independent of `N`!
  have hU_est : ∀ (t : I), ∀ a ∈ F,
      ‖(U t : E) * seqIota B (H t a) * star (U t : E) -
        (seqIota B (H t a) * fr.e₀ + ∑ j : Fin N, seqIota B (H (grid j.succ) a) * fr.Q j)‖ ≤
        50 * δ := by
    intro t a ha
    obtain ⟨m, hm1, hm2⟩ := exists_grid_interval hN t
    have hU_conj : (U t : E) * seqIota B (H t a) * star (U t : E) =
        seqIota B (H t a) * fr.e₀ +
          ∑ j : Fin N, Uj j t * (seqIota B (H t a) * fr.Q j) * star (Uj j t) :=
      sum_cornerUnitaries_conj fr.he₀_sa fr.he₀_sq fr.hQ_sa fr.hQ_mul fr.heQ (fun j ↦ hUj_cu j t)
        (hcomm_o2j (H t a) ⟨0, hN⟩).1 (fun j ↦ (hcomm_o2j (H t a) j).2.1.symm)
    rw [hU_conj, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine norm_sum_orthogonal_corners Finset.univ fr.Q
      (fun j ↦ Uj j t * (seqIota B (H t a) * fr.Q j) * star (Uj j t) -
        seqIota B (H (grid j.succ) a) * fr.Q j)
      (fun j _ ↦ fr.hQ_sa j) (fun i _ j _ ↦ fr.hQ_mul i j) (fun j _ ↦ ?_) (by positivity)
      (fun j _ ↦ ?_)
    · have hq2 := (fr.hO2 j).p_mul_p
      have hsujQ : star (Uj j t) * fr.Q j = star (Uj j t) := by
        have := congrArg star (hUj_cu j t).1; simpa [star_mul, fr.hQ_sa j] using this
      have hQ_xj := (hcomm_o2j (H (grid j.succ) a) j).2.1
      rw [mul_sub, sub_mul]
      congr 1
      · calc fr.Q j * (Uj j t * (seqIota B (H t a) * fr.Q j) * star (Uj j t)) * fr.Q j
            = (fr.Q j * Uj j t) * (seqIota B (H t a) * fr.Q j) * (star (Uj j t) * fr.Q j) := by
              simp only [mul_assoc]
          _ = Uj j t * (seqIota B (H t a) * fr.Q j) * star (Uj j t) := by
              rw [(hUj_cu j t).1, hsujQ]
      · calc fr.Q j * (seqIota B (H (grid j.succ) a) * fr.Q j) * fr.Q j
            = (fr.Q j * seqIota B (H (grid j.succ) a)) * (fr.Q j * fr.Q j) := by
              simp only [mul_assoc]
          _ = (seqIota B (H (grid j.succ) a) * fr.Q j) * fr.Q j := by rw [hQ_xj.eq, hq2]
          _ = seqIota B (H (grid j.succ) a) * (fr.Q j * fr.Q j) := by simp only [mul_assoc]
          _ = seqIota B (H (grid j.succ) a) * fr.Q j := by rw [hq2]
    · let s : I := clampUnit ((N : ℝ) * (t : ℝ) - (m.val : ℝ))
      have hUj_eq : Uj j t = (γ j m s : E) * (Y j m.castSucc : E) * fr.Q j :=
        glueCornerPath_eq_on hN (fr.hO2 j).p_mul_p (hY_q j) (hγ0 j) (hγ1 j) m hm1 hm2
      rw [hUj_eq, corner_unitary_conj_eq (fr.hQ_sa j) (fr.hO2 j).p_mul_p (γ j m s) (Y j m.castSucc)
        (hγ_fix j m s) (hY_q j m.castSucc).symm (hcomm_o2j (H t a) j).2.1, ← sub_mul]
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (fr.hO2 j).norm_p_le_one (norm_nonneg _)).trans ?_
      rw [mul_one]
      refine norm_corner_conj_three (xm := seqIota B (H (grid m.castSucc) a)) ?_ ?_ ?_
      · rw [← map_sub, norm_seqIota]
        apply hosc a ha
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
        change |(N : ℝ) * (t : ℝ) - (N : ℝ) * ((m.val : ℝ) / (N : ℝ))| ≤ 1
        rw [mul_div_cancel₀ _ hNne, abs_le]; constructor <;> linarith
      · have hyeq : (Y j m.castSucc : E) * seqIota B (H (grid m.castSucc) a) *
              star (Y j m.castSucc : E) - seqIota B (H (grid j.succ) a) =
            seqIota B ((y j m.castSucc : B) * H (grid m.castSucc) a *
              star (y j m.castSucc : B) - H (grid j.succ) a) := by
          simp only [Y, map_sub, map_mul, map_star]
        rw [hyeq, norm_seqIota]
        exact hy_spec j m.castSucc a ha
      · obtain ⟨_, hQ, ht1, hst1, ht2, hst2⟩ := hcomm_o2j (H (grid j.succ) a) j
        have h16 := hγ_comm j m (seqIota B (H (grid j.succ) a)) hQ ht1 hst1 ht2 hst2 s
        have h3 := hZjm_comm j m a ha
        linarith
  -- Combine `U` with `givensTrackPath`: `Z t := star (U t) * givensTrackPath hN hs t * U 0`
  obtain ⟨s, hs, hgiv⟩ := fr.exists_givensTrack hN
  let Z : I → unitary E := fun t ↦ star (U t) * givensTrackPath hN hs t * U 0
  have hZ_cont : Continuous Z :=
    ((continuous_star.comp hU_cont).mul (continuous_givensTrackPath hN hs)).mul continuous_const
  have hZ0 : Z 0 = 1 := by simp [Z, givensTrackPath_zero]
  have hZ_track : ∀ t : I, ∀ a ∈ F,
      ‖(Z t : E) * seqIota B (H 0 a) * star (Z t : E) - seqIota B (H t a)‖ < 103 * δ := by
    intro t a ha
    refine norm_givens_track_combine hδ (hU_est 0 a ha) ?_ (hU_est t a ha)
    refine hgiv (fun u ↦ seqIota B (H u a)) (fun u ↦ ?_) hδ.le (fun t₁ t₂ hclose ↦ ?_) t
    · obtain ⟨h0, hs0, h1, hs1⟩ := hcomm_B (H u a)
      exact ⟨h0.symm, hs0.symm, h1.symm, hs1.symm⟩
    · rw [← map_sub, norm_seqIota]; exact hosc a ha t₁ t₂ hclose
  -- Lift `Z : I → unitary E` to `u : I → unitary B` with error `< 103 * δ + ε / 2 < ε`
  obtain ⟨u, hu_cont, hu0, hu_track⟩ :=
    exists_unitaryPath_lift_of_seqPath H hH_cont F (half_pos hε) Z hZ_cont hZ0 hZ_track
  refine ⟨u, hu_cont, hu0, fun t a ha ↦ ?_⟩
  have ht := hu_track t a ha
  dsimp [δ] at ht
  linarith

/-- **Homotopy Uniqueness for Kirchberg Algebras**: any two homotopic unital `*`-homomorphisms
between unital Kirchberg algebras are strongly asymptotically unitarily equivalent. -/
theorem strongAsympUnitaryEquiv_of_homotopic
    (hA : IsKirchbergAlgebra A) (hB : IsKirchbergAlgebra B)
    {φ ψ : A →⋆ₐ[ℂ] B} (h : HomotopicStarAlgHom φ ψ) :
    StrongAsympUnitaryEquiv φ ψ := by
  have _ : TopologicalSpace.SeparableSpace A := hA.1
  exact strongAsympUnitaryEquiv_of_hasBasicHomotopyPath
    (hasBasicHomotopyPath_of_isKirchbergAlgebra hA hB) h

end StageTwo

end CStarAlgebra.Kirchberg
