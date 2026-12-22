module

public import PaperLib.Combinatorics.Ramsey.PartitionRegular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith

/-!
# Rado Columns Condition, Projection Ranks, and Deuber Kernel Basis
-/

open Finset
open scoped BigOperators

namespace Matrix

public section

private lemma cast_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (x : n → ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ (x j : ℚ)) =
      fun i ↦ (A.mulVec x i : ℚ) := by
  ext i; simp [mulVec, dotProduct]

private lemma cast_mulVec_zero {m n : Type*} [Fintype n] (A : Matrix m n ℤ) {x : n → ℤ}
    (hx : A.mulVec x = 0) :
    (A.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ (x j : ℚ)) = 0 := by
  ext i; rw [cast_mulVec]; simp [hx]

private lemma existsPosKer {m₀ n₀ : ℕ} {A : Matrix (Fin m₀) (Fin n₀) ℤ}
    (hpr : A.IsPartitionRegular) :
    ∃ x : Fin n₀ → ℕ+,
      (A.map (Int.cast : ℤ → ℚ)).mulVec (fun k ↦ (x k : ℚ)) = 0 :=
  let ⟨_, x, _, hx⟩ := hpr.exists_mono_mulVec_eq_zero (fun _ : ℕ+ ↦ ())
  ⟨x, by simpa using cast_mulVec_zero A hx⟩

private lemma clearDenoms {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (D : ℕ) (r : ι → ℤ), 0 < D ∧ ∀ i, (r i : ℚ) = D * q i := by
  cases nonempty_fintype ι
  let D := ∏ i, (q i).den
  refine ⟨D, fun i ↦ (q i).num * (D / (q i).den : ℕ),
    prod_pos fun i _ ↦ (q i).den_pos, fun i ↦ ?_⟩
  have h : ((D / (q i).den : ℕ) : ℚ) * (q i).den = D := by
    exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, mul_assoc,
    mul_comm ((q i).den : ℚ), h, mul_comm]

/-- Rado's columns condition necessity for partition-regular integer matrices. -/
theorem satisfiesColumnsCondition_of_isPartitionRegular
    {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) (hpr : A.IsPartitionRegular) :
    (A.map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition := by
  classical
  cases nonempty_fintype m
  let AQ := A.map (Int.cast : ℤ → ℚ)
  let cSpan (S : Finset n) := Submodule.span ℚ {v : m → ℚ | ∃ j ∈ S, AQ.col j = v}
  have hw (p : Finset n × Finset n) :
      ∃ r : m → ℤ, (∑ j ∈ p.2, AQ.col j) ∉ cSpan p.1 →
        (∀ j ∈ p.1, ∑ i, r i * A i j = 0) ∧ (∑ j ∈ p.2, ∑ i, r i * A i j) ≠ 0 := by
    by_cases hm : (∑ j ∈ p.2, AQ.col j) ∈ cSpan p.1
    · exact ⟨0, fun h ↦ absurd hm h⟩
    · obtain ⟨φ, hφv, hφS⟩ := Submodule.exists_le_ker_of_notMem hm
      obtain ⟨D, r, hD, hr⟩ := clearDenoms fun i ↦ φ (Pi.single i 1)
      have hdot (w : m → ℚ) : ∑ i, (r i : ℚ) * w i = D * φ w := by
        have hw : w = ∑ i, w i • Pi.single i (1 : ℚ) := by ext j; simp [Pi.single_apply]
        conv_rhs => rw [hw, map_sum]
        simp only [hr, map_smul, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      refine ⟨r, fun _ ↦ ⟨fun j hj ↦ Int.cast_eq_zero (α := ℚ).mp ?_, fun h0 ↦ ?_⟩⟩
      · simpa [AQ] using (hdot (AQ.col j)).trans <| by
          rw [LinearMap.mem_ker.mp (hφS (Submodule.subset_span ⟨j, hj, rfl⟩)), mul_zero]
      · exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hφv <| by
          rw [map_sum, mul_sum]; simp_rw [← hdot]
          simpa [AQ] using congrArg (Int.cast : ℤ → ℚ) h0
  let vMap p := (∑ j ∈ p.2, ∑ i, (hw p).choose i * A i j).natAbs
  let B := univ.sup vMap
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 2)
  let mP (x : ℕ+) := (x : ℕ) / p ^ ((x : ℕ).factorization p)
  obtain ⟨u, x, hmono, hsol⟩ := hpr.exists_mono_mulVec_eq_zero (κ := Fin (p - 1 + 1)) fun y ↦
    ⟨mP y % p, by have := Nat.mod_lt (mP y) hp.pos; have := hp.pos; omega⟩
  let e j := (x j : ℕ).factorization p
  let iso := (univ.image e).orderIsoOfFin rfl
  let Bp s := univ.filter fun j ↦ e j = (iso s).val
  rw [satisfiesColumnsCondition_iff]
  refine ⟨#(univ.image e), Bp, ?_, ?_, ?_, ?_⟩
  · intro s; rcases mem_image.mp (iso s).property with ⟨j, -, hj⟩
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  · intro _ _ hne j h1 h2
    exact hne (iso.injective (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)))
  · intro j
    exact ⟨iso.symm ⟨e j, mem_image_of_mem _ (mem_univ j)⟩,
      mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  · intro s
    let Sp := (univ.filter (· < s)).biUnion Bp
    have hsp : Submodule.span ℚ
        {v : m → ℚ | ∃ u < s, ∃ j ∈ Bp u, AQ.col j = v} = cSpan Sp := by
      congr 1; ext v
      simp only [Set.mem_ofPred_eq, Sp, mem_biUnion, mem_filter, mem_univ, true_and]; grind
    rw [hsp]; by_contra hnm
    have hspec := (hw (Sp, Bp s)).choose_spec hnm
    let c j := ∑ i, (hw (Sp, Bp s)).choose i * A i j
    have hc0 j (hj : e j < (iso s).val) : c j = 0 := hspec.1 j <| mem_biUnion.mpr
      ⟨iso.symm ⟨e j, mem_image_of_mem _ (mem_univ j)⟩,
        mem_filter.mpr ⟨mem_univ _, iso.lt_iff_lt.mp (by rw [iso.apply_symm_apply]; exact hj)⟩,
        mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
    let vs := (iso s).val
    let G := univ.filter fun j ↦ vs ≤ e j
    let f j := c j * ((p : ℤ) ^ (e j - vs) * (mP (x j) : ℤ))
    have hdiv : ∑ j ∈ G, f j = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero vs (Nat.cast_ne_zero.mpr hp.ne_zero))
      rw [mul_sum]
      have h1 : ∑ j ∈ G, (p : ℤ) ^ vs * f j = ∑ j, c j * (x j : ℤ) :=
        (sum_congr rfl fun j hj ↦ by
          have hn : p ^ vs * (p ^ (e j - vs) * mP (x j)) = x j := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (mem_filter.mp hj).2]
            exact Nat.ordProj_mul_ordCompl_eq_self _ _
          have hx : (x j : ℤ) = (p : ℤ) ^ vs * ((p : ℤ) ^ (e j - vs) * mP (x j)) := by
            exact_mod_cast hn.symm
          dsimp only [f]; rw [hx]; ring).trans
        (sum_subset (filter_subset _ _) fun j _ hj ↦ by
          rw [hc0 j (by simp only [G, mem_filter, mem_univ, true_and] at hj; omega), zero_mul])
      rw [h1]; simp_rw [c, sum_mul, mul_assoc]; rw [sum_comm]
      exact sum_eq_zero fun i _ ↦ by
        rw [← mul_sum, show ∑ j, A i j * (x j : ℤ) = 0 from congrFun hsol i, mul_zero]
    have hdvd : (p : ℤ) ∣ (u.val : ℤ) * ∑ j ∈ Bp s, c j := by
      have htot : (u.val : ℤ) * ∑ j ∈ Bp s, c j =
          (∑ j ∈ Bp s, c j * ((u.val : ℤ) - (mP (x j) : ℤ))) - ∑ j ∈ G \ Bp s, f j := by
        have h1 : (u.val : ℤ) * ∑ j ∈ Bp s, c j -
            ∑ j ∈ Bp s, c j * ((u.val : ℤ) - (mP (x j) : ℤ)) = ∑ j ∈ Bp s, f j := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun j hj ↦ by
            rw [show f j = c j * (mP (x j) : ℤ) by simp [f, vs, (mem_filter.mp hj).2]]; ring
        linarith [sum_sdiff (f := f) (show Bp s ⊆ G from
          fun j hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.ge⟩)]
      rw [htot]
      refine dvd_sub (dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (Int.dvd_iff_emod_eq_zero.mpr <| by
        rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod,
          show mP (x j) % p = u.val from congrArg Fin.val (hmono j),
          Nat.mod_eq_of_lt (by omega), sub_self, Int.zero_emod]) _) (dvd_sum fun j hj ↦ by
        simp only [mem_sdiff, G, Bp, mem_filter, mem_univ, true_and] at hj
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _)
    have hds : p ∣ (∑ j ∈ Bp s, c j).natAbs := (hp.dvd_mul.mp <| Int.ofNat_dvd.mp <| by
      simpa [Int.natAbs_mul] using Int.dvd_natAbs.mpr hdvd).resolve_left fun hd ↦ by
        rcases mem_image.mp (iso s).property with ⟨j₀, -, -⟩
        exact Nat.not_dvd_ordCompl hp (x j₀).ne_zero <| Nat.dvd_of_mod_eq_zero <|
          (congrArg Fin.val (hmono j₀)).trans (Nat.eq_zero_of_dvd_of_lt hd (by omega))
    have h1 : p ≤ (∑ j ∈ Bp s, c j).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hspec.2) hds
    have h2 : (∑ j ∈ Bp s, c j).natAbs ≤ B := le_sup (f := vMap) (mem_univ (Sp, Bp s))
    omega

private lemma finrank_ker_mulVecLin {m₀ n₀ : ℕ} (AQ : Matrix (Fin m₀) (Fin n₀) ℚ) :
    Module.finrank ℚ (LinearMap.ker AQ.mulVecLin) + AQ.rank = n₀ := by
  rw [← Matrix.finrank_range_mulVecLin, add_comm]
  simpa using LinearMap.finrank_range_add_finrank_ker AQ.mulVecLin

/-- Rank-nullity identity for coordinate projection on `ker(A ⊗ ℚ)`. -/
theorem finrank_range_coordProj {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀) (W : Finset (Fin n₀)) :
    let AQ := A.map (Int.cast : ℤ → ℚ)
    let rWc := (AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank
    let πW : LinearMap.ker AQ.mulVecLin →ₗ[ℚ] (W → ℚ) :=
      { toFun := fun x j ↦ x.val j.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rWc ≤ m₀ ∧ m₀ ≤ #W + rWc ∧
      Module.finrank ℚ (LinearMap.range πW) = #W + rWc - m₀ := by
  classical
  intro AQ rWc πW
  let Wc := {j : Fin n₀ // j ∉ W}
  let A_Wc : Matrix (Fin m₀) Wc ℚ := AQ.submatrix id fun j : Wc ↦ j.val
  have hsum (f : Fin n₀ → ℚ) (hf : ∀ j ∈ W, f j = 0) :
      ∑ j : Wc, f j.val = ∑ j, f j := by
    rw [← sum_subtype (univ \ W) (by simp) f]
    exact sum_subset (subset_univ _) fun j _ hj ↦ hf j (by simpa using hj)
  let e : LinearMap.ker πW ≃ₗ[ℚ] LinearMap.ker A_Wc.mulVecLin :=
    { toFun := fun x ↦ ⟨fun j ↦ x.val.val j.val, LinearMap.mem_ker.mpr <| funext fun i ↦ by
        change ∑ j : Wc, AQ i j.val * x.val.val j.val = 0
        rw [← show ∑ j, AQ i j * x.val.val j =
            0 from congrFun (LinearMap.mem_ker.mp x.val.property) i]
        exact hsum (fun j ↦ AQ i j * x.val.val j) fun j hj ↦ by
          rw [show x.val.val j =
              0 from congrFun (LinearMap.mem_ker.mp x.property) ⟨j, hj⟩, mul_zero]⟩
      invFun := fun y ↦ ⟨⟨fun j ↦ if hj : j ∉ W then y.val ⟨j, hj⟩ else 0,
        LinearMap.mem_ker.mpr <| funext fun i ↦ by
          change ∑ j, AQ i j * (if hj : j ∉ W then y.val ⟨j, hj⟩ else 0) = 0
          rw [← hsum _ fun j hj ↦ by simp [hj]]
          exact (sum_congr rfl fun j _ ↦ by simp [A_Wc, j.property]).trans
            (congrFun (LinearMap.mem_ker.mp y.property) i)⟩,
        LinearMap.mem_ker.mpr <| funext fun j ↦ by simp [πW, j.property]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by
        ext j; by_cases hj : j ∉ W
        · simp [hj]
        · simp [hj, show x.val.val j = 0 from
            congrFun (LinearMap.mem_ker.mp x.property) ⟨j, not_not.mp hj⟩]
      right_inv := fun y ↦ by ext j; simp [j.property] }
  have h1 : rWc ≤ m₀ := by simpa using Matrix.rank_le_card_height A_Wc
  have h2 := finrank_ker_mulVecLin AQ; rw [hrank] at h2
  have h3 : Module.finrank ℚ (LinearMap.ker πW) + rWc = n₀ - #W := by
    rw [e.finrank_eq]; change _ + A_Wc.rank = _; rw [← Matrix.finrank_range_mulVecLin, add_comm]
    simpa [Wc, Fintype.card_subtype_compl] using
      LinearMap.finrank_range_add_finrank_ker A_Wc.mulVecLin
  have h4 := LinearMap.finrank_range_add_finrank_ker πW
  have h5 : #W ≤ n₀ := by simpa using card_le_univ W
  omega

/-- Coordinate-projection dimension lower bound `≥ 2` for irredundant matrices. -/
theorem two_le_projDim_of_irredundant {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀)
    (hpr : A.IsPartitionRegular)
    (hirred : ∀ i j : Fin n₀, i ≠ j →
      ∃ x : Fin n₀ → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j)
    {W : Finset (Fin n₀)} (hW : 2 ≤ #W) :
    m₀ + 1 < #W + ((A.map (Int.cast : ℤ → ℚ)).submatrix id
      fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank := by
  let AQ := A.map (Int.cast : ℤ → ℚ)
  let πW : LinearMap.ker AQ.mulVecLin →ₗ[ℚ] (W → ℚ) :=
    { toFun := fun x j ↦ x.val j.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨_, hmle, hfinW⟩ := finrank_range_coordProj A hrank W
  obtain ⟨i, hiW, j, hjW, hij⟩ := one_lt_card.mp (by omega : 1 < #W)
  obtain ⟨x₀, hx₀⟩ := existsPosKer hpr
  have hxi : (x₀ i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x₀ i).ne_zero
  let lam : ℚ := (x₀ j : ℚ) / (x₀ i : ℚ)
  have hlp : 0 < lam := div_pos (Nat.cast_pos.mpr (x₀ j).pos) (Nat.cast_pos.mpr (x₀ i).pos)
  have ⟨x₁, hx₁, hne⟩ : ∃ x, AQ.mulVec x = 0 ∧ x j ≠ lam * x i := by
    by_contra hall; push Not at hall
    by_cases h1 : lam = 1
    · obtain ⟨x, hx, hne⟩ := hirred i j hij; exact hne (by simpa [h1] using (hall x hx).symm)
    · have hstep (a b : Fin n₀) (μ : ℚ) (hμ : 1 < μ)
          (hp : ∀ x, AQ.mulVec x = 0 → x b = μ * x a) : False := by
        have hμR : (1 : ℝ) < μ := by exact_mod_cast hμ
        obtain ⟨_, y, hγ, hys⟩ := hpr.exists_mono_mulVec_eq_zero fun k : ℕ+ ↦
          (if Int.floor (Real.log (k : ℝ) / Real.log μ) % 2 = 0 then 0 else 1 : Fin 2)
        have hyR : ((y b : ℕ) : ℝ) = μ * ((y a : ℕ) : ℝ) := by
          exact_mod_cast (hp _ (by simpa [AQ] using cast_mulVec_zero A hys) :
            (y b : ℚ) = μ * (y a : ℚ))
        have hdiv : Real.log ((y b : ℕ) : ℝ) / Real.log μ =
            Real.log ((y a : ℕ) : ℝ) / Real.log μ + 1 := by
          rw [hyR, Real.log_mul (by linarith) (Nat.cast_pos.mpr (y a).pos).ne',
            add_div, div_self (Real.log_pos hμR).ne', add_comm]
        have hc := (hγ b).trans (hγ a).symm
        rw [hdiv, Int.floor_add_one] at hc; split_ifs at hc <;> omega
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · exact hstep j i lam⁻¹ ((one_lt_inv₀ hlp).mpr hlt) fun x hx ↦ by
          rw [hall x hx, inv_mul_cancel_left₀ hlp.ne']
      · exact hstep i j lam hgt hall
  let v₀ : LinearMap.range πW := ⟨πW ⟨fun k ↦ (x₀ k : ℚ), hx₀⟩, ⟨_, rfl⟩⟩
  let v₁ : LinearMap.range πW := ⟨πW ⟨x₁, hx₁⟩, ⟨_, rfl⟩⟩
  have hli : LinearIndependent ℚ ![v₁, v₀] := linearIndependent_fin2.mpr ⟨fun h0 ↦
      hxi (congrFun (congrArg Subtype.val h0) ⟨i, hiW⟩), fun a ha ↦ by
    have h0 := congrFun (congrArg Subtype.val ha) ⟨i, hiW⟩
    have h1 := congrFun (congrArg Subtype.val ha) ⟨j, hjW⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, v₀, v₁, πW, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1
    apply hne; rw [← h1, ← h0]; dsimp only [lam]; field_simp [hxi]⟩
  have h2 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2; dsimp only [πW, AQ] at h2; omega

/-- Density and dimension bounds for irredundant partition-regular matrices. -/
theorem oneDensity_properties_of_irredundant
    {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hm : 1 ≤ m₀) (hmn : m₀ < n₀)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀)
    (hpr : A.IsPartitionRegular)
    (hirred : ∀ i j : Fin n₀, i ≠ j →
      ∃ x : Fin n₀ → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j) :
    let AQ := A.map (Int.cast : ℤ → ℚ)
    let m1 : ℝ := sSup ((fun W : Finset (Fin n₀) ↦
      ((#W : ℝ) - 1) / ((#W : ℝ) - 1 -
        ((AQ.rank : ℝ) -
          ((AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank : ℝ)))) ''
      {W : Finset (Fin n₀) | 2 ≤ #W ∧ AQ.rank + 1 <
        #W + (AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank})
    2 ≤ n₀ - m₀ ∧ 3 ≤ n₀ ∧ 1 < m1 ∧
      ∀ W : Finset (Fin n₀), 2 ≤ #W →
        ((#W : ℝ) - 1) / m1 ≤
          ((#W + (AQ.submatrix id
            fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank - m₀ : ℕ) : ℝ) - 1 := by
  intro AQ m1
  let rW (W : Finset (Fin n₀)) := (AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank
  have h2W W (hW : 2 ≤ #W) : m₀ + 1 < #W + rW W :=
    two_le_projDim_of_irredundant A hrank hpr hirred hW
  have hr0 : rW univ = 0 :=
    Nat.le_zero.mp <| (Matrix.rank_le_card_width _).trans_eq (by simp)
  have hd2 : 2 ≤ n₀ - m₀ := by
    have := h2W univ (by rw [card_univ, Fintype.card_fin]; omega)
    rw [card_univ, Fintype.card_fin, hr0] at this; omega
  have hleW W (hW : 2 ≤ #W) :
      ((#W : ℝ) - 1) / (((#W + rW W - m₀ : ℕ) : ℝ) - 1) ≤ m1 := by
    have hg := h2W W hW
    have hle : ((#W : ℝ) - 1) / ((#W : ℝ) - 1 - ((AQ.rank : ℝ) - rW W)) ≤ m1 :=
      le_csSup ((Set.Finite.image _ (Set.toFinite _)).bddAbove)
        ⟨W, ⟨hW, by rwa [hrank]⟩, rfl⟩
    convert hle using 2; rw [hrank, Nat.cast_sub (by omega), Nat.cast_add]; ring
  have hm1 : 1 < m1 := by
    have hu := hleW univ (by rw [card_univ, Fintype.card_fin]; omega)
    rw [card_univ, Fintype.card_fin, hr0, add_zero, Nat.cast_sub (by omega)] at hu
    have h2 : (m₀ + 2 : ℝ) ≤ n₀ := by exact_mod_cast (by omega : m₀ + 2 ≤ n₀)
    have h1 : (1 : ℝ) ≤ m₀ := Nat.one_le_cast.mpr hm
    exact lt_of_lt_of_le (by rw [one_lt_div (by linarith)]; linarith) hu
  refine ⟨hd2, by omega, hm1, fun W hW ↦ ?_⟩
  have hg := h2W W hW
  have h : (2 : ℝ) ≤ ((#W + rW W - m₀ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ #W + rW W - m₀)
  rw [div_le_iff₀ (by linarith)]
  linarith [(div_le_iff₀ (by linarith)).mp (hleW W hW)]

/-- Fiber cardinality bound for integer solutions matching `val` on `W`. -/
theorem coord_fiber_card_le {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀)
    (W : Finset (Fin n₀)) (N : ℕ) (val : W → ℕ) :
    let AQ := A.map (Int.cast : ℤ → ℚ)
    let rWc := (AQ.submatrix id fun j : {j : Fin n₀ // j ∉ W} ↦ j.val).rank
    #((Fintype.piFinset fun _ : Fin n₀ ↦ Icc 1 N).filter fun x ↦
        A.mulVec (fun j ↦ (x j : ℤ)) = 0 ∧ ∀ j : W, x j.val = val j) ≤
      N ^ ((n₀ - m₀) - (#W + rWc - m₀)) := by
  classical
  intro AQ rWc
  let Wc := {j : Fin n₀ // j ∉ W}
  let A_Wc : Matrix (Fin m₀) Wc ℚ := AQ.submatrix id fun j : Wc ↦ j.val
  obtain ⟨b, hbv, hbsp, hbli⟩ := exists_linearIndependent ℚ (Set.range A_Wc.col)
  have hb_fin : Finite b := ((Set.finite_range _).subset hbv).to_subtype
  cases nonempty_fintype b
  let g (y : b) := (hbv y.property).choose
  have hg y : A_Wc.col (g y) = y.val := (hbv y.property).choose_spec
  have hginj : Function.Injective g := fun _ _ h ↦ Subtype.ext (by rw [← hg, ← hg, h])
  let B := univ.image g
  have hBcard : #B = rWc := by
    rw [card_image_of_injective _ hginj, card_univ, ← finrank_span_eq_card hbli,
      Subtype.range_coe, hbsp, finrank_span_range_col]
  let F := univ \ B
  have hFcard : #F = (n₀ - m₀) - (#W + rWc - m₀) := by
    have ⟨_, hmle, _⟩ := finrank_range_coordProj A hrank W
    have h1 : Fintype.card Wc = n₀ - #W := by simp [Wc, Fintype.card_subtype_compl]
    have hmle' : m₀ ≤ #W + rWc := hmle
    have h3 := card_le_univ B
    have h4 : #W ≤ n₀ := by simpa using card_le_univ W
    rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega
  let Sols := (Fintype.piFinset fun _ : Fin n₀ ↦ Icc 1 N).filter fun x ↦
    A.mulVec (fun j ↦ (x j : ℤ)) = 0 ∧ ∀ j : W, x j.val = val j
  let projF (x : Fin n₀ → ℕ) (j : F) := x j.val.val
  have hinj : Set.InjOn projF Sols := by
    intro x₁ hx₁ x₂ hx₂ heq
    rcases mem_filter.mp hx₁ with ⟨_, hs₁, hv₁⟩
    rcases mem_filter.mp hx₂ with ⟨_, hs₂, hv₂⟩
    let d j := (x₁ j : ℚ) - (x₂ j : ℚ)
    have hds : AQ.mulVec d = 0 := by
      simpa [AQ, d] using cast_mulVec_zero A
        (x := (fun j ↦ (x₁ j : ℤ)) - fun j ↦ (x₂ j : ℤ))
        (by rw [mulVec_sub, hs₁, hs₂, sub_self])
    have hdn j (hj : j ∉ univ.image fun y : b ↦ (g y).val) : d j = 0 := by
      by_cases hjW : j ∈ W
      · simp [d, hv₁ ⟨j, hjW⟩, hv₂ ⟨j, hjW⟩]
      · have hjF : (⟨j, hjW⟩ : Wc) ∈ F := mem_sdiff.mpr ⟨mem_univ _, fun hB ↦ by
          rcases mem_image.mp hB with ⟨y, -, hy⟩
          exact hj (mem_image.mpr ⟨y, mem_univ _, congrArg Subtype.val hy⟩)⟩
        simp [d, show x₁ j = x₂ j from congrFun heq ⟨⟨j, hjW⟩, hjF⟩]
    have hsumB : ∑ y : b, d (g y).val • y.val = 0 := by
      ext i; rw [← congrFun hds i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hg, col_apply,
        A_Wc, submatrix_apply, id_eq, mulVec, dotProduct]
      rw [← sum_subset (subset_univ (univ.image fun y : b ↦ (g y).val))
          fun j _ hj ↦ by rw [hdn j hj, mul_zero],
        sum_image fun _ _ _ _ h ↦ hginj (Subtype.ext h)]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hdB := Fintype.linearIndependent_iff.mp hbli (fun y ↦ d (g y).val) hsumB
    ext j; exact_mod_cast sub_eq_zero.mp (show d j = 0 by
      by_cases hj : j ∈ univ.image fun y : b ↦ (g y).val
      · rcases mem_image.mp hj with ⟨y, -, rfl⟩; exact hdB y
      · exact hdn j hj)
  calc #Sols = #(Sols.image projF) := (card_image_of_injOn hinj).symm
    _ ≤ #(Fintype.piFinset fun _ : F ↦ Icc 1 N) := card_le_card fun y hy ↦ by
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp
            (mem_filter.mp hx).1 j.val.val
    _ = N ^ ((n₀ - m₀) - (#W + rWc - m₀)) := by
        simp [Fintype.card_piFinset, Nat.card_Icc, hFcard]

/-- Singleton coordinate-projection dimension lower bound `≥ 1`. -/
theorem one_le_projDim_singleton {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀)
    (hpr : A.IsPartitionRegular) (i : Fin n₀) :
    1 ≤ 1 + ((A.map (Int.cast : ℤ → ℚ)).submatrix id
      fun j : {j : Fin n₀ // j ∉ ({i} : Finset (Fin n₀))} ↦ j.val).rank - m₀ := by
  obtain ⟨_, _, hfin⟩ := finrank_range_coordProj A hrank {i}
  rw [card_singleton] at hfin
  obtain ⟨x₀, hx₀⟩ := existsPosKer hpr
  rw [← hfin]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_, ⟨⟨fun k ↦ (x₀ k : ℚ), hx₀⟩, rfl⟩⟩, fun h0 ↦
      Nat.cast_ne_zero.mpr (x₀ i).ne_zero
        (congrFun (congrArg Subtype.val h0) ⟨i, mem_singleton_self i⟩)⟩

private lemma extendLI {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {t d : ℕ} (hd : Module.finrank ℚ V = d) {w : Fin t → V} (hw : LinearIndependent ℚ w) :
    ∃ (ht : t ≤ d) (u : Fin d → V),
      LinearIndependent ℚ u ∧ ∀ s : Fin t, u ⟨s.val, lt_of_lt_of_le s.isLt ht⟩ = w s := by
  have htd : t ≤ d := by simpa [hd] using hw.fintype_card_le_finrank
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span ℚ (Set.range w))
  have hTfin : Module.finrank ℚ T = d - t := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hT
    have h2 := finrank_span_eq_card hw; rw [Fintype.card_fin] at h2; omega
  let bT := Module.finBasisOfFinrankEq ℚ T hTfin
  let e := (finCongr (Nat.add_sub_of_le htd).symm).trans finSumFinEquiv.symm
  refine ⟨htd, Sum.elim w (fun k ↦ (bT k : V)) ∘ e, (hw.sum_type
    (bT.linearIndependent.map' T.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
    (hT.disjoint.mono_right <| Submodule.span_le.mpr <|
      by rintro _ ⟨k, rfl⟩; exact (bT k).property)).comp e e.injective, fun s ↦ by
    change Sum.elim w _ (finSumFinEquiv.symm (Fin.castAdd (d - t) s)) = w s
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl⟩

/-- Deuber upper-triangular kernel basis for irredundant partition-regular matrices. -/
theorem exists_deuber_kernel_basis {m₀ n₀ : ℕ} (A : Matrix (Fin m₀) (Fin n₀) ℤ)
    (hmn : m₀ < n₀)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = m₀)
    (hpr : A.IsPartitionRegular)
    (hirred : ∀ i j : Fin n₀, i ≠ j →
      ∃ x : Fin n₀ → ℚ, (A.map (Int.cast : ℤ → ℚ)).mulVec x = 0 ∧ x i ≠ x j) :
    ∃ (c₀ p₀ : ℕ) (u : Fin (n₀ - m₀) → (Fin n₀ → ℤ))
      (blk : Fin n₀ → Fin (n₀ - m₀)),
      1 ≤ c₀ ∧ 1 ≤ p₀ ∧
      (∀ r, A.mulVec (u r) = 0) ∧
      LinearIndependent ℚ (fun r j ↦ (u r j : ℚ)) ∧
      (∀ j, u (blk j) j = (c₀ : ℤ)) ∧
      (∀ j r, r < blk j → u r j = 0) ∧
      (∀ j r, blk j < r → (u r j).natAbs ≤ p₀) ∧
      (∀ i j : Fin n₀, i ≠ j → ∃ r, u r i ≠ u r j) := by
  classical
  let AQ := A.map (Int.cast : ℤ → ℚ)
  rcases satisfiesColumnsCondition_iff.mp (satisfiesColumnsCondition_of_isPartitionRegular A hpr)
    with ⟨t, B, hBne, hBdisj, hBcov, hBspan⟩
  have hα (s : Fin t) : ∃ α : Fin n₀ → ℚ, (∀ j, α j ≠ 0 → ∃ u < s, j ∈ B u) ∧
      ∑ j ∈ B s, AQ.col j = ∑ j, α j • AQ.col j := by
    let prev := (univ.filter (· < s)).biUnion B
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
      (show ∑ j ∈ B s, AQ.col j ∈
          Submodule.span ℚ (Set.range fun j : prev ↦ AQ.col j.val) by
        convert hBspan s using 2; ext v
        simp only [Set.mem_range, Subtype.exists, prev, mem_biUnion, mem_filter, mem_univ,
          true_and, Set.mem_ofPred_eq]; grind)
    refine ⟨fun j ↦ if h : j ∈ prev then β ⟨j, h⟩ else 0, fun j hj ↦ ?_, ?_⟩
    · by_cases h : j ∈ prev
      · simpa [prev] using h
      · simp [h] at hj
    · rw [← hβ, ← sum_subset (subset_univ prev) (fun j _ hj ↦ by simp [hj]),
        ← sum_coe_sort prev]
      exact sum_congr rfl fun j _ ↦ by simp [j.property]
  let α s := (hα s).choose
  let wQ s j : ℚ := (if j ∈ B s then 1 else 0) - α s j
  have hwK (s : Fin t) : wQ s ∈ LinearMap.ker AQ.mulVecLin := by
    rw [LinearMap.mem_ker]; ext i
    have h := congrFun (hα s).choose_spec.2 i
    simp only [Finset.sum_apply, col_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [α, wQ, mulVec, dotProduct, mul_sub, sum_sub_distrib, mul_ite, h,
      show ∑ j, AQ i j * α s j = ∑ j, α s j * AQ i j from
        sum_congr rfl fun _ _ ↦ mul_comm _ _]
  have hα0 {s u : Fin t} (hsu : s ≤ u) {j} (hj : j ∈ B u) : α s j = 0 := by_contra fun h ↦
    let ⟨u', hu', hju⟩ := (hα s).choose_spec.1 j h
    hBdisj u' u (lt_of_lt_of_le hu' hsu).ne j hju hj
  have hwD (s : Fin t) {j} (hj : j ∈ B s) : wQ s j = 1 := by simp [wQ, hj, hα0 le_rfl hj]
  have hwL {s u : Fin t} (hsu : s < u) {j} (hj : j ∈ B u) : wQ s j = 0 := by
    have hns : j ∉ B s := fun h ↦ hBdisj s u hsu.ne j h hj
    simp [wQ, hns, hα0 hsu.le hj]
  let wK s : LinearMap.ker AQ.mulVecLin := ⟨wQ s, hwK s⟩
  have hwLI : LinearIndependent ℚ wK := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    suffices ∀ k (s : Fin t), t - 1 - s.val = k → g s = 0 from fun s ↦ this _ s rfl
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro s hk; obtain ⟨j, hj⟩ := hBne s
    have hv : ∑ u, g u * wQ u j = 0 := by
      simpa [wK, Submodule.coe_sum, Submodule.coe_smul] using congrFun (congrArg Subtype.val hg) j
    rw [sum_eq_single s (fun u _ hus ↦ by
      rcases lt_or_gt_of_ne hus with hlt | hgt
      · rw [hwL hlt hj, mul_zero]
      · rw [ih _ (by omega) u rfl, zero_mul]) (by simp), hwD s hj, mul_one] at hv
    exact hv
  let d := n₀ - m₀
  have hdim : Module.finrank ℚ (LinearMap.ker AQ.mulVecLin) = d := by
    have h := finrank_ker_mulVecLin AQ; rw [hrank] at h; omega
  obtain ⟨htd, uKer, huLI, huEq⟩ := extendLI hdim hwLI
  obtain ⟨c₀, rAll, hc₀, hrAll⟩ :=
    clearDenoms fun p : Fin d × Fin n₀ ↦ (uKer p.1).val p.2
  have hc0ne : (c₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₀.ne'
  let u r j := rAll (r, j)
  have huEq' r : (fun j ↦ (u r j : ℚ)) = (c₀ : ℚ) • (uKer r).val :=
    funext fun j ↦ hrAll (r, j)
  let blk (j : Fin n₀) : Fin d := ⟨(hBcov j).choose.val, lt_of_lt_of_le (hBcov j).choose.isLt htd⟩
  let p₀ := max 1 ((univ : Finset (Fin d × Fin n₀)).sup fun p ↦ (u p.1 p.2).natAbs)
  refine ⟨c₀, p₀, u, blk, hc₀, le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; ext i
    have h1 : AQ.mulVec (fun j ↦ (u r j : ℚ)) = 0 := by
      rw [huEq' r, mulVec_smul, show AQ.mulVec (uKer r).val = 0 from
        LinearMap.mem_ker.mp (uKer r).property, smul_zero]
    simpa [AQ, cast_mulVec] using congrFun h1 i
  · convert (huLI.map' (LinearMap.ker AQ.mulVecLin).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).units_smul
      (fun _ ↦ Units.mk0 (c₀ : ℚ) hc0ne) using 1
    exact funext huEq'
  · intro j; exact_mod_cast (by
      rw [hrAll (blk j, j),
        show (uKer (blk j)).val = wQ (hBcov j).choose from congrArg Subtype.val (huEq _),
        hwD _ (hBcov j).choose_spec, mul_one] : (u (blk j) j : ℚ) = c₀)
  · intro j r hr; exact Int.cast_eq_zero (α := ℚ).mp <| by
      rw [hrAll (r, j), show (uKer r).val = wQ ⟨r.val, lt_trans hr (hBcov j).choose.isLt⟩ from
        congrArg Subtype.val (huEq ⟨r.val, lt_trans hr (hBcov j).choose.isLt⟩),
        hwL hr (hBcov j).choose_spec, mul_zero]
  · exact fun j r _ ↦ le_max_of_le_right
      (le_sup (f := fun p : _ × _ ↦ (u p.1 p.2).natAbs) (mem_univ (r, j)))
  · intro i j hij; obtain ⟨x, hx, hne⟩ := hirred i j hij
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp <|
      (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card huLI, Fintype.card_fin, hdim])).symm ▸
        (Submodule.mem_top : (⟨x, hx⟩ : LinearMap.ker AQ.mulVecLin) ∈ ⊤)
    by_contra hall; push Not at hall
    have hq r : (uKer r).val i = (uKer r).val j := mul_left_cancel₀ hc0ne <| by
      rw [← hrAll (r, i), ← hrAll (r, j)]; exact_mod_cast hall r
    have he k : (∑ r, g r • uKer r).val k = x k := congrFun (congrArg Subtype.val hg) k
    exact hne (by rw [← he i, ← he j]; simp [hq])

end

end Matrix
