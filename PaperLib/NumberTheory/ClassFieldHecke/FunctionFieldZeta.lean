/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldRay

/-!
# Ray-Class L-Series and Partial Zeta Functions for Global Function Fields

This module builds on `FunctionFieldRay` to establish the analytic estimates needed for the
second fundamental inequality of global function-field class field theory:

1. Ray-class L-series `rayLSeries`, partial zeta functions `rayZetaAway`, and finite Euler products
   `rayEulerProd` and `rayZetaEulerProd`.
2. Absolute summability (`summable_rayZetaAway`, `summable_rayLSeries`) and finite Euler product
   convergence (`tendsto_rayEulerProd_rayLSeries`, `tendsto_rayZetaEulerProd_rayZetaAway`).
3. Uniform boundedness of `rayLSeries t χ` on `[0, |k|⁻¹)` for any nontrivial finite-order
   character `χ ≠ 1` (`exists_norm_rayLSeries_le_of_ne_one`).
4. Exact first-order pole bounds at `t = |k|⁻¹` for `rayZetaAway S t` (`exists_rayZetaAway_bounds`).
-/

open TauCeti.AlgebraicGeometry Filter Topology
open scoped BigOperators WithZero

namespace TauCeti.FunctionField

public section

section RayLSeries

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

omit [Finite k] in
private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Divisor k F)
    (Q : Place k F) :
    (∑ i ∈ s, f i).coeff Q = ∑ i ∈ s, (f i).coeff Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WeilDivisor.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, WeilDivisor.coeff_add, ih, Finset.sum_insert ha]

omit [Field k] [Finite k] [Field F] [Algebra k F] in
private theorem prod_tsum_eq_tsum_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℂ) (hf : ∀ i ∈ s, Summable fun e ↦ ‖f i e‖) :
    (∏ i ∈ s.attach, ∑' e : ℕ, f i.val e) = ∑' g : s → ℕ, ∏ i : s, f i.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have _ : Unique (↥(∅ : Finset ι) → ℕ) :=
      ⟨⟨fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩,
        fun g ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | insert a s has ih =>
    have hfa : Summable fun e ↦ ‖f a e‖ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Summable fun e ↦ ‖f i e‖ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hnorm_prod : Summable fun g : s → ℕ ↦ ‖∏ i : s, f i.val (g i)‖ := by
      have hreal : ∀ (t : Finset ι), (∀ i ∈ t, Summable fun e ↦ ‖f i e‖) →
          Summable fun g : t → ℕ ↦ ∏ i : t, ‖f i.val (g i)‖ := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _
          have _ : Unique (↥(∅ : Finset ι) → ℕ) :=
            ⟨⟨fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩,
              fun g ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩
          exact (hasSum_fintype _).summable
        | insert b t hbt iht =>
          intro hft
          have h1 := hft b (Finset.mem_insert_self b t)
          have h2 := iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi)
          have hmul : Summable fun p : ℕ × (t → ℕ) ↦ ‖f b p.1‖ * ∏ i : t, ‖f i.val (p.2 i)‖ :=
            Summable.mul_of_nonneg h1 h2 (fun _ ↦ norm_nonneg _)
              (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          let ebt : (ℕ × (↥t → ℕ)) ≃ (↥(insert b t) → ℕ) :=
            { toFun := fun p i ↦ if h : i.val = b then p.1
                else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
              invFun := fun g ↦ (g ⟨b, Finset.mem_insert_self b t⟩,
                fun i ↦ g ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
              left_inv := fun ⟨n, g⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by
                have hne : i.val ≠ b := fun h ↦ hbt (h ▸ i.property)
                simp [hne])
              right_inv := fun g ↦ funext fun i ↦ by
                by_cases h : i.val = b
                · simp only [h, ↓reduceDIte]
                  congr 1; exact Subtype.ext h.symm
                · simp only [h, ↓reduceDIte] }
          refine (ebt.summable_iff).mp (hmul.congr fun p ↦ ?_)
          let Fp : ι → ℝ := fun x ↦ ‖f x (if h : x = b then p.1
            else if hx : x ∈ t then p.2 ⟨x, hx⟩ else 0)‖
          have hmatch : (∏ i : ↥(insert b t), ‖f i.val (ebt p i)‖) =
              ∏ x ∈ insert b t, Fp x := by
            rw [← (insert b t).prod_attach Fp]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            by_cases h : i.val = b
            · simp only [ebt, Equiv.coe_fn_mk, Fp, h, ↓reduceDIte]
            · have hi : i.val ∈ t := (Finset.mem_insert.mp i.property).resolve_left h
              simp only [ebt, Equiv.coe_fn_mk, Fp, h, hi, ↓reduceDIte]
          have hsub : (∏ x ∈ t, Fp x) = ∏ i : t, ‖f i.val (p.2 i)‖ := by
            rw [← t.prod_attach Fp]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hne : i.val ≠ b := fun h ↦ hbt (h ▸ i.property)
            simp only [Fp, hne, i.property, ↓reduceDIte]
          change _ = ∏ i : ↥(insert b t), ‖f i.val (ebt p i)‖
          rw [hmatch, Finset.prod_insert hbt, hsub]
          simp only [Fp, ↓reduceDIte]
      exact (hreal s hfs).congr fun g ↦ (norm_prod Finset.univ _).symm
    have hlhs : (∏ i ∈ (insert a s).attach, ∑' e : ℕ, f i.val e) =
        (∑' e : ℕ, f a e) * ∏ i ∈ s.attach, ∑' e : ℕ, f i.val e := by
      rw [Finset.prod_attach (insert a s) (fun x ↦ ∑' e : ℕ, f x e),
        Finset.prod_insert has, Finset.prod_attach s (fun x ↦ ∑' e : ℕ, f x e)]
    rw [hlhs, hih, tsum_mul_tsum_of_summable_norm hfa hnorm_prod]
    let e : (ℕ × (↥s → ℕ)) ≃ (↥(insert a s) → ℕ) :=
      { toFun := fun p i ↦ if h : i.val = a then p.1
          else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
        invFun := fun g ↦ (g ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ g ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
        left_inv := fun ⟨n, g⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by
          have hne : i.val ≠ a := fun h ↦ has (h ▸ i.property)
          simp [hne])
        right_inv := fun g ↦ funext fun i ↦ by
          by_cases h : i.val = a
          · simp only [h, ↓reduceDIte]
            congr 1; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte] }
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun p ↦ ?_
    let Fp : ι → ℂ := fun x ↦ f x (if h : x = a then p.1
      else if hx : x ∈ s then p.2 ⟨x, hx⟩ else 0)
    have hmatch : (∏ i : ↥(insert a s), f i.val (e p i)) = ∏ x ∈ insert a s, Fp x := by
      rw [← (insert a s).prod_attach Fp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : i.val = a
      · simp only [e, Equiv.coe_fn_mk, Fp, h, ↓reduceDIte]
      · have hi : i.val ∈ s := (Finset.mem_insert.mp i.property).resolve_left h
        simp only [e, Equiv.coe_fn_mk, Fp, h, hi, ↓reduceDIte]
    have hsub : (∏ x ∈ s, Fp x) = ∏ i : s, f i.val (p.2 i) := by
      rw [← s.prod_attach Fp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hne : i.val ≠ a := fun h ↦ has (h ▸ i.property)
      simp only [Fp, hne, i.property, ↓reduceDIte]
    rw [hmatch, Finset.prod_insert has, hsub]
    simp only [Fp, ↓reduceDIte]

/-- Effective divisors of `F / k` supported away from a finite set of places `S`. -/
abbrev effAway (S : Finset (Place k F)) : Type _ :=
  {D : divAway S // 0 ≤ (D : Divisor k F)}

/-- Finite set of places outside `S` of degree at most `N`. -/
noncomputable def placesAwayLe (hF : IsFunctionField k F) (S : Finset (Place k F)) (N : ℕ) :
    Finset (Place k F) := by
  classical
  exact ((Place.finite_setOf_degree_le hF N).toFinset).filter (· ∉ S)

@[simp]
theorem mem_placesAwayLe_iff (hF : IsFunctionField k F) (S : Finset (Place k F)) (N : ℕ)
    (P : Place k F) : P ∈ placesAwayLe hF S N ↔ P.degree ≤ N ∧ P ∉ S := by
  classical
  simp [placesAwayLe]

/-- The partial zeta series `∑_{D ≥ 0, supp(D) ∩ S = ∅} t^{deg D}`. -/
@[expose] noncomputable def rayZetaAway (S : Finset (Place k F)) (t : ℝ) : ℝ :=
  ∑' D : effAway S, t ^ (Divisor.degree D.val.val).toNat

omit [Finite k] in
theorem rayZetaAway_def (S : Finset (Place k F)) (t : ℝ) :
    rayZetaAway S t = ∑' D : effAway S, t ^ (Divisor.degree D.val.val).toNat := rfl

/-- The ray-class L-series `∑_{D ≥ 0, supp(D) ∩ S = ∅} χ([D]) t^{deg D}`. -/
@[expose] noncomputable def rayLSeries (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) (t : ℝ)
    (χ : Multiplicative (RayCl hF S m hm) →* ℂˣ) : ℂ :=
  ∑' D : effAway S,
    ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val)) : ℂˣ) : ℂ) *
      (t : ℂ) ^ (Divisor.degree D.val.val).toNat

omit [Finite k] in
theorem rayLSeries_def (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) (t : ℝ)
    (χ : Multiplicative (RayCl hF S m hm) →* ℂˣ) :
    rayLSeries hF S m hm t χ = ∑' D : effAway S,
      ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val)) : ℂˣ) : ℂ) *
        (t : ℂ) ^ (Divisor.degree D.val.val).toNat := rfl

/-- Finite Euler product over a finite set of places `T` disjoint from `S`. -/
@[expose] noncomputable def rayEulerProd (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) (T : Finset (Place k F)) (hTS : Disjoint T S)
    (t : ℝ) (χ : Multiplicative (RayCl hF S m hm) →* ℂˣ) : ℂ :=
  ∏ P ∈ T.attach,
    ((1 : ℂ) - ((χ (rayPlaceClass hF S m hm P.val
      (Finset.disjoint_left.mp hTS P.property)) : ℂˣ) : ℂ) * (t : ℂ) ^ P.val.degree)⁻¹

omit [Finite k] in
theorem rayEulerProd_def (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) (T : Finset (Place k F)) (hTS : Disjoint T S)
    (t : ℝ) (χ : Multiplicative (RayCl hF S m hm) →* ℂˣ) :
    rayEulerProd hF S m hm T hTS t χ = ∏ P ∈ T.attach,
      ((1 : ℂ) - ((χ (rayPlaceClass hF S m hm P.val
        (Finset.disjoint_left.mp hTS P.property)) : ℂˣ) : ℂ) * (t : ℂ) ^ P.val.degree)⁻¹ := rfl

/-- Real finite Euler product for the partial zeta function away from `S`. -/
@[expose] noncomputable def rayZetaEulerProd (T : Finset (Place k F)) (t : ℝ) : ℝ :=
  ∏ P ∈ T, (1 - t ^ P.degree)⁻¹

theorem natCard_effAway_deg_eq (hF : IsFunctionField k F) {S : Finset (Place k F)}
    (hS : S.Nonempty) (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) {γ₀ d₀ : ℤ}
    (hRR : ∀ D : Divisor k F, d₀ ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D - γ₀)
    {n : ℕ} (hn : d₀ + Divisor.degree (rayModulus S m) ≤ (n : ℤ)) :
    (∀ c : RayCl hF S m hm, rayDeg hF S m hm c = n →
      Nat.card (rayEffSet hF S m hm c) =
        Nat.card k ^ ((n : ℤ) - Divisor.degree (rayModulus S m) - γ₀).toNat) := by
  intro c hc
  rw [natCard_rayEffSet_eq hF hS m hm hRR (hc.symm ▸ hn), hc]

omit [Finite k] in
private theorem exists_pos_rayDeg_gen (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) :
    ∃ (δ : ℕ) (g₀ : RayCl hF S m hm), 0 < δ ∧ rayDeg hF S m hm g₀ = δ ∧
      ∀ c : RayCl hF S m hm, (δ : ℤ) ∣ rayDeg hF S m hm c := by
  have hinf : Infinite (Place k F) := Place.infinite hF
  obtain ⟨P, hPS⟩ := Infinite.exists_notMem_finset S
  have hPmem : (P.degree : ℤ) ∈ (rayDeg hF S m hm).range :=
    ⟨QuotientAddGroup.mk (divAwayOfPoint S P hPS), by
      rw [rayDeg_mk]; exact Divisor.degree_ofPoint P⟩
  obtain ⟨a, ha⟩ := (rayDeg hF S m hm).range.isAddCyclic.exists_generator
  have ha0 : (a : ℤ) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := ha ⟨(P.degree : ℤ), hPmem⟩
    have hval : t * (a : ℤ) = (P.degree : ℤ) := by
      have h := congrArg Subtype.val ht
      simpa only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_id] using h
    rw [h0, mul_zero] at hval
    have hpos := P.one_le_degree_of_isFunctionField hF
    omega
  set δ : ℕ := (a : ℤ).natAbs
  have hδpos : 0 < δ := Int.natAbs_pos.mpr ha0
  have hδmem : (δ : ℤ) ∈ (rayDeg hF S m hm).range := by
    rcases Int.natAbs_eq (a : ℤ) with h | h
    · exact h ▸ a.property
    · have hneg : (δ : ℤ) = -(a : ℤ) := by omega
      rw [hneg]
      exact (rayDeg hF S m hm).range.neg_mem a.property
  obtain ⟨g₀, hg₀⟩ := hδmem
  refine ⟨δ, g₀, hδpos, hg₀, fun c ↦ ?_⟩
  obtain ⟨t, ht⟩ := ha ⟨rayDeg hF S m hm c, ⟨c, rfl⟩⟩
  have hval : t * (a : ℤ) = rayDeg hF S m hm c := by
    have h := congrArg Subtype.val ht
    simpa only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_id] using h
  rw [← hval]
  rcases Int.natAbs_eq (a : ℤ) with h | h
  · exact ⟨t, by simp [δ, ← h, mul_comm]⟩
  · have ha_eq : (a : ℤ) = -(δ : ℤ) := by omega
    exact ⟨-t, by rw [ha_eq]; ring⟩

/-- Degree fiber of `effAway S` at degree `n : ℕ`. -/
abbrev effAwayDeg (S : Finset (Place k F)) (n : ℕ) : Type _ :=
  {D : effAway S // (Divisor.degree D.val.val).toNat = n}

theorem finite_effAwayDeg (hF : IsFunctionField k F) (S : Finset (Place k F)) (n : ℕ) :
    Finite (effAwayDeg S n) := by
  have hfin := Divisor.finite_setOf_nonneg_degree_le hF n
  have _ : Finite {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D ≤ (n : ℤ)} := hfin.to_subtype
  refine Finite.of_injective
    (fun D : effAwayDeg S n ↦ (⟨D.val.val.val, D.val.property, by
      have h0 : 0 ≤ Divisor.degree D.val.val.val := Divisor.degree_nonneg D.val.property
      omega⟩ : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D ≤ (n : ℤ)})) ?_
  intro D₁ D₂ h
  dsimp only at h
  exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))

/-- Degree-`n` coefficient of `rayLSeries`. -/
noncomputable def rayLSeriesCoeff (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P)
    (χ : Multiplicative (RayCl hF S m hm) →* ℂˣ) (n : ℕ) : ℂ :=
  have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
  let _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
  ∑ D : effAwayDeg S n, ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ)

private theorem norm_unit_eq_one_of_isOfFinOrder {u : ℂˣ} (hu : IsOfFinOrder u) :
    ‖(u : ℂ)‖ = 1 := by
  obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hpow : ((u : ℂ)) ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, hk, Units.val_one]
  have hnorm : ‖(u : ℂ)‖ ^ k = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_left_inj₀ (norm_nonneg (u : ℂ)) zero_le_one hkpos.ne').mp (by rw [hnorm, one_pow])

/-- For nonempty `S`, `#(effAwayDeg S n)` grows at most like `C * |k|^n`. -/
theorem exists_card_effAwayDeg_le (hF : IsFunctionField k F) {S : Finset (Place k F)}
    (hS : S.Nonempty) (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (Nat.card (effAwayDeg S n) : ℝ) ≤ C * (Nat.card k : ℝ) ^ n := by
  classical
  obtain ⟨γ₀, d₀, hRR⟩ := exists_forall_dim_eq_degree_sub hF
  have _ : Finite (rayDeg hF S m hm).ker := finite_ker_rayDeg hF S m hm
  have _ : Fintype (rayDeg hF S m hm).ker := Fintype.ofFinite _
  let hR : ℕ := Nat.card (rayDeg hF S m hm).ker
  let M : Divisor k F := rayModulus S m
  let N₀ : ℕ := (max 0 (d₀ + Divisor.degree M)).toNat
  let q : ℝ := (Nat.card k : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by
    change (1 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := k)).ne'
  let C_small : ℝ := ∑ i ∈ Finset.range N₀, (Nat.card (effAwayDeg S i) : ℝ)
  let C_big : ℝ := (hR : ℝ) * q ^ (max 0 (-(Divisor.degree M + γ₀))).toNat
  refine ⟨C_small + C_big, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · have hle1 : (Nat.card (effAwayDeg S n) : ℝ) ≤ C_small :=
      Finset.single_le_sum (f := fun i ↦ (Nat.card (effAwayDeg S i) : ℝ))
        (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr hn)
    have hqpow : (1 : ℝ) ≤ q ^ n := one_le_pow₀ hq1
    nlinarith [show 0 ≤ C_big by positivity]
  · push Not at hn
    have hn_int : d₀ + Divisor.degree M ≤ (n : ℤ) := by omega
    by_cases hne : ∃ c₀ : RayCl hF S m hm, rayDeg hF S m hm c₀ = n
    · obtain ⟨c₀, hc₀⟩ := hne
      let fiberCls : Set (RayCl hF S m hm) := {c | rayDeg hF S m hm c = n}
      let eCls : (rayDeg hF S m hm).ker ≃ fiberCls :=
        { toFun := fun x ↦ ⟨c₀ + x.val, by
            change rayDeg hF S m hm (c₀ + x.val) = n
            rw [map_add, hc₀, AddMonoidHom.mem_ker.mp x.property, add_zero]⟩
          invFun := fun c ↦ ⟨c.val - c₀, by
            rw [AddMonoidHom.mem_ker, map_sub, c.property, hc₀, sub_self]⟩
          left_inv := fun x ↦ Subtype.ext (add_sub_cancel_left c₀ x.val)
          right_inv := fun c ↦ Subtype.ext (add_sub_cancel c₀ c.val) }
      have _ : Fintype fiberCls := Fintype.ofEquiv _ eCls
      have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
      have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
      let eSig : effAwayDeg S n ≃ Σ c : fiberCls, rayEffSet hF S m hm c.val :=
        { toFun := fun D ↦ ⟨⟨QuotientAddGroup.mk D.val.val, by
            change rayDeg hF S m hm (QuotientAddGroup.mk D.val.val) = n
            rw [rayDeg_mk]
            have h0 : 0 ≤ Divisor.degree D.val.val.val := Divisor.degree_nonneg D.val.property
            have hdn := D.property
            omega⟩, ⟨D.val.val, ⟨D.val.property, rfl⟩⟩⟩
          invFun := fun p ↦ ⟨⟨p.2.val, p.2.property.1⟩, by
            have hdeg : Divisor.degree p.2.val.val = n := by
              have h1 : rayDeg hF S m hm p.1.val = n := p.1.property
              rw [← p.2.property.2, rayDeg_mk] at h1
              exact h1
            rw [hdeg, Int.toNat_natCast]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨c, hc⟩, ⟨D, ⟨hD0, hDc⟩⟩⟩ ↦ by
            cases hDc
            rfl }
      have _ : Finite (Σ c : fiberCls, rayEffSet hF S m hm c.val) := Finite.of_equiv _ eSig
      have _ (c : fiberCls) : Finite (rayEffSet hF S m hm c.val) :=
        Finite.of_injective (fun x ↦ (⟨c, x⟩ : Σ c : fiberCls, rayEffSet hF S m hm c.val))
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
      have _ (c : fiberCls) : Fintype (rayEffSet hF S m hm c.val) := Fintype.ofFinite _
      have hcard_eq : Nat.card (effAwayDeg S n) =
          hR * Nat.card k ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat := by
        rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hterm (c : fiberCls) :
            Fintype.card (rayEffSet hF S m hm c.val) =
              Nat.card k ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat := by
          rw [← Nat.card_eq_fintype_card]
          exact natCard_effAway_deg_eq hF hS m hm hRR hn_int c.val c.property
        simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        congr 1
        rw [← Nat.card_eq_fintype_card, ← Nat.card_congr eCls]
      rw [hcard_eq, Nat.cast_mul, Nat.cast_pow]
      have hexp : ((n : ℤ) - Divisor.degree M - γ₀).toNat ≤
          n + (max 0 (-(Divisor.degree M + γ₀))).toNat := by omega
      have hpow_le : q ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat ≤
          q ^ (n + (max 0 (-(Divisor.degree M + γ₀))).toNat) :=
        pow_le_pow_right₀ hq1 hexp
      rw [pow_add, mul_comm (q ^ n)] at hpow_le
      have hle2 : (hR : ℝ) * q ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat ≤ C_big * q ^ n := by
        dsimp only [C_big]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg hR)
      nlinarith [show 0 ≤ C_small * q ^ n by positivity]
    · have hempty : IsEmpty (effAwayDeg S n) := ⟨fun D ↦ by
        apply hne
        refine ⟨QuotientAddGroup.mk D.val.val, ?_⟩
        have h0 : 0 ≤ Divisor.degree D.val.val.val := Divisor.degree_nonneg D.val.property
        have hdn := D.property
        rw [rayDeg_mk]
        omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
      positivity

/-- For any finite `S` (including `S = ∅`), `#(effAwayDeg S n)` grows at most like `C * |k|^n`. -/
private theorem exists_card_effAwayDeg_le_any (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ n : ℕ, (Nat.card (effAwayDeg S n) : ℝ) ≤ C₀ * (Nat.card k : ℝ) ^ n := by
  classical
  by_cases hSne : S.Nonempty
  · exact exists_card_effAwayDeg_le hF hSne (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    obtain ⟨P₀⟩ := Place.nonempty hF
    obtain ⟨C₁, hC₁0, hC₁⟩ := exists_card_effAwayDeg_le hF (Finset.singleton_nonempty P₀)
      (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
    have hP₀deg : 1 ≤ P₀.degree := P₀.one_le_degree_of_isFunctionField hF
    have hq2 : (2 : ℝ) ≤ (Nat.card k : ℝ) := by
      have _ : Fintype k := Fintype.ofFinite k
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
    refine ⟨2 * C₁, by positivity, fun n ↦ ?_⟩
    let f : effAwayDeg (∅ : Finset (Place k F)) n →
        Σ r : Fin (n + 1), effAwayDeg ({P₀} : Finset (Place k F)) (n - r.val * P₀.degree) :=
      fun D ↦
        let r : ℕ := (D.val.val.val.coeff P₀).toNat
        have hr0 : 0 ≤ D.val.val.val.coeff P₀ := (WeilDivisor.nonneg_iff _).mp D.val.property P₀
        have hrle : r ≤ n := by
          have hle := Divisor.coeff_le_degree hF D.val.property P₀
          have hdeg0 := Divisor.degree_nonneg D.val.property
          have hdn := D.property
          omega
        let E : Divisor k F := D.val.val.val - (r : ℤ) • WeilDivisor.ofPoint P₀
        have hE0 : 0 ≤ E := (WeilDivisor.nonneg_iff _).mpr fun P ↦ by
          rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
          by_cases hP : P = P₀
          · subst hP
            rw [WeilDivisor.coeff_ofPoint_self]
            simp only [mul_one]
            omega
          · rw [WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero, sub_zero]
            exact (WeilDivisor.nonneg_iff _).mp D.val.property P
        have hEaway : E ∈ divAway ({P₀} : Finset (Place k F)) := fun P hP ↦ by
          rw [Finset.mem_singleton.mp hP, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_self]
          simp only [mul_one]
          omega
        have hEdeg : (Divisor.degree E).toNat = n - r * P₀.degree := by
          have hdegE : Divisor.degree E = Divisor.degree D.val.val.val - (r : ℤ) * P₀.degree := by
            rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint]
          have hdeg0 := Divisor.degree_nonneg D.val.property
          have hdegE0 := Divisor.degree_nonneg hE0
          have hdn := D.property
          omega
        ⟨⟨r, Nat.lt_succ_of_le hrle⟩, ⟨⟨⟨E, hEaway⟩, hE0⟩, hEdeg⟩⟩
    have hf_inj : Function.Injective f := by
      intro D₁ D₂ hEq
      have hr : (D₁.val.val.val.coeff P₀).toNat = (D₂.val.val.val.coeff P₀).toNat :=
        congrArg (fun p ↦ p.1.val) hEq
      have hE : D₁.val.val.val - ((D₁.val.val.val.coeff P₀).toNat : ℤ) • WeilDivisor.ofPoint P₀ =
          D₂.val.val.val - ((D₂.val.val.val.coeff P₀).toNat : ℤ) • WeilDivisor.ofPoint P₀ :=
        congrArg (fun p ↦ p.2.val.val.val) hEq
      rw [hr] at hE
      exact Subtype.ext (Subtype.ext (Subtype.ext (sub_left_inj.mp hE)))
    have _ : Finite (effAwayDeg (∅ : Finset (Place k F)) n) := finite_effAwayDeg hF ∅ n
    have _ : Fintype (effAwayDeg (∅ : Finset (Place k F)) n) := Fintype.ofFinite _
    have _ (r : Fin (n + 1)) :
        Finite (effAwayDeg ({P₀} : Finset (Place k F)) (n - r.val * P₀.degree)) :=
      finite_effAwayDeg hF {P₀} (n - r.val * P₀.degree)
    have _ (r : Fin (n + 1)) :
        Fintype (effAwayDeg ({P₀} : Finset (Place k F)) (n - r.val * P₀.degree)) :=
      Fintype.ofFinite _
    have hcard_le : Nat.card (effAwayDeg (∅ : Finset (Place k F)) n) ≤
        ∑ r : Fin (n + 1),
          Nat.card (effAwayDeg ({P₀} : Finset (Place k F)) (n - r.val * P₀.degree)) := by
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card (effAwayDeg ∅ n)
          ≤ Fintype.card (Σ r : Fin (n + 1), effAwayDeg {P₀} (n - r.val * P₀.degree)) :=
            Fintype.card_le_of_injective f hf_inj
        _ = ∑ r : Fin (n + 1), Nat.card (effAwayDeg {P₀} (n - r.val * P₀.degree)) := by
            rw [Fintype.card_sigma]
            refine Finset.sum_congr rfl fun r _ ↦ Nat.card_eq_fintype_card.symm
    set q : ℝ := (Nat.card k : ℝ)
    have hqpos : 0 < q := by linarith
    calc (Nat.card (effAwayDeg ∅ n) : ℝ)
        ≤ ∑ r : Fin (n + 1), (Nat.card (effAwayDeg {P₀} (n - r.val * P₀.degree)) : ℝ) := by
          exact_mod_cast hcard_le
      _ ≤ ∑ r : Fin (n + 1), C₁ * q ^ (n - r.val * P₀.degree) :=
          Finset.sum_le_sum fun r _ ↦ hC₁ (n - r.val * P₀.degree)
      _ ≤ ∑ r : Fin (n + 1), C₁ * (q ^ n * (q⁻¹) ^ r.val) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ hC₁0
          have hle_exp : n - r.val * P₀.degree ≤ n - r.val :=
            Nat.sub_le_sub_left (Nat.le_mul_of_pos_right r.val hP₀deg) n
          have h1 : q ^ (n - r.val * P₀.degree) ≤ q ^ (n - r.val) :=
            pow_le_pow_right₀ (by linarith) hle_exp
          have h2 : q ^ (n - r.val) = q ^ n * (q⁻¹) ^ r.val := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hqpos.ne'), ← pow_add,
              Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)]
          linarith
      _ = C₁ * q ^ n * ∑ r ∈ Finset.range (n + 1), (q⁻¹) ^ r := by
          rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (q⁻¹) ^ r) (n + 1), Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ C₁ * q ^ n * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hqinv_ne : q⁻¹ ≠ 1 := ne_of_lt ((inv_lt_one_iff₀).mpr (Or.inr (by linarith)))
          have hgeom : ∑ r ∈ Finset.range (n + 1), (q⁻¹) ^ r =
              (1 - (q⁻¹) ^ (n + 1)) / (1 - q⁻¹) := by
            rw [geom_sum_eq hqinv_ne]
            have h1 : q⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hqinv_ne
            have h2 : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr hqinv_ne.symm
            rw [div_eq_div_iff h1 h2]
            ring
          rw [hgeom]
          have hqinv : q⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) hq2
          have hnum : 1 - (q⁻¹) ^ (n + 1) ≤ 1 := by
            have : 0 ≤ (q⁻¹) ^ (n + 1) := by positivity
            linarith
          rw [div_le_iff₀ (by linarith)]
          linarith
      _ = 2 * C₁ * q ^ n := by ring

private noncomputable def effAwaySigmaEquiv (S : Finset (Place k F)) :
    (Σ n : ℕ, effAwayDeg S n) ≃ effAway S where
  toFun p := p.2.val
  invFun D := ⟨(Divisor.degree D.val.val).toNat, ⟨D, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, hD⟩⟩ ↦ by subst hD; rfl
  right_inv _ := rfl

/-- Absolute summability of `rayZetaAway` for `0 ≤ t < |k|⁻¹`. -/
theorem summable_rayZetaAway (hF : IsFunctionField k F) (S : Finset (Place k F))
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card k : ℝ) * t < 1) :
    Summable fun D : effAway S ↦ t ^ (Divisor.degree D.val.val).toNat := by
  classical
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_card_effAwayDeg_le_any hF S
  have hgeom : Summable fun n : ℕ ↦ C₀ * ((Nat.card k : ℝ) * t) ^ n :=
    (summable_geometric_of_lt_one (by positivity) htq).mul_left C₀
  have hsum_deg :
      Summable fun n : ℕ ↦ ∑' D : effAwayDeg S n, t ^ (Divisor.degree D.val.val.val).toNat := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun _ ↦ pow_nonneg ht0 _) (fun n ↦ ?_) hgeom
    have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
    have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
    rw [tsum_fintype]
    calc ∑ D : effAwayDeg S n, t ^ (Divisor.degree D.val.val.val).toNat
        = ∑ _D : effAwayDeg S n, t ^ n := Finset.sum_congr rfl fun D _ ↦ by rw [D.property]
      _ = (Nat.card (effAwayDeg S n) : ℝ) * t ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ (C₀ * (Nat.card k : ℝ) ^ n) * t ^ n :=
          mul_le_mul_of_nonneg_right (hC₀ n) (pow_nonneg ht0 _)
      _ = C₀ * ((Nat.card k : ℝ) * t) ^ n := by rw [mul_pow]; ring
  refine ((effAwaySigmaEquiv S).summable_iff).mp ?_
  refine (summable_sigma_of_nonneg (fun _ ↦ pow_nonneg ht0 _)).mpr ⟨fun n ↦ ?_, hsum_deg⟩
  have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
  have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
  exact (hasSum_fintype _).summable

private theorem summable_natCard_effAwayDeg (hF : IsFunctionField k F) (S : Finset (Place k F))
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card k : ℝ) * t < 1) :
    Summable fun n : ℕ ↦ (Nat.card (effAwayDeg S n) : ℝ) * t ^ n := by
  have hsumZ := summable_rayZetaAway hF S ht0 htq
  refine (Summable.sigma ((effAwaySigmaEquiv S).summable_iff.mpr hsumZ)).congr fun n ↦ ?_
  have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
  have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
  rw [tsum_fintype, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun D _ ↦ by simp [effAwaySigmaEquiv, D.property]

/-- Absolute summability of `rayLSeries` for a finite-order character and `0 ≤ t < |k|⁻¹`. -/
theorem summable_rayLSeries (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) {t : ℝ} (ht0 : 0 ≤ t)
    (htq : (Nat.card k : ℝ) * t < 1) {χ : Multiplicative (RayCl hF S m hm) →* ℂˣ}
    (hχfin : ∀ c, IsOfFinOrder (χ c)) :
    Summable fun D : effAway S ↦
      ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val)) : ℂˣ) : ℂ) *
        (t : ℂ) ^ (Divisor.degree D.val.val).toNat := by
  refine Summable.of_norm_bounded (summable_rayZetaAway hF S ht0 htq) fun D ↦ ?_
  rw [norm_mul, norm_unit_eq_one_of_isOfFinOrder (hχfin _), one_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht0]

theorem rayLSeries_eq_tsum_deg (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) {t : ℝ} (ht0 : 0 ≤ t)
    (htq : (Nat.card k : ℝ) * t < 1) {χ : Multiplicative (RayCl hF S m hm) →* ℂˣ}
    (hχfin : ∀ c, IsOfFinOrder (χ c)) :
    rayLSeries hF S m hm t χ = ∑' n : ℕ, rayLSeriesCoeff hF S m hm χ n * (t : ℂ) ^ n := by
  have hsum : Summable (fun p : Σ n : ℕ, effAwayDeg S n ↦
      ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk p.2.val.val)) : ℂˣ) : ℂ) *
        (t : ℂ) ^ (Divisor.degree p.2.val.val.val).toNat) :=
    ((effAwaySigmaEquiv S).summable_iff).mpr (summable_rayLSeries hF S m hm ht0 htq hχfin)
  have hfib (n : ℕ) : Summable fun D : effAwayDeg S n ↦
      ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ) *
        (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat := by
    have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
    have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  rw [rayLSeries, ← Equiv.tsum_eq (effAwaySigmaEquiv S)]
  refine (hsum.tsum_sigma' hfib).trans ?_
  congr 1
  funext n
  have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
  have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
  rw [tsum_fintype, rayLSeriesCoeff, Finset.sum_mul]
  refine Finset.sum_congr (by ext x; simp) fun D _ ↦ ?_
  simp only [D.property]

theorem rayZetaAway_eq_tsum_deg (hF : IsFunctionField k F) (S : Finset (Place k F))
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card k : ℝ) * t < 1) :
    rayZetaAway S t = ∑' n : ℕ, (Nat.card (effAwayDeg S n) : ℝ) * t ^ n := by
  have hsum : Summable (fun p : Σ n : ℕ, effAwayDeg S n ↦
      t ^ (Divisor.degree p.2.val.val.val).toNat) :=
    ((effAwaySigmaEquiv S).summable_iff).mpr (summable_rayZetaAway hF S ht0 htq)
  have hfib (n : ℕ) : Summable fun D : effAwayDeg S n ↦ t ^
      (Divisor.degree D.val.val.val).toNat := by
    have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
    have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  rw [rayZetaAway, ← Equiv.tsum_eq (effAwaySigmaEquiv S)]
  refine (hsum.tsum_sigma' hfib).trans ?_
  congr 1
  funext n
  have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
  have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
  rw [tsum_fintype, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  simp only [D.property]

/-- Exact finite-Euler-product expansion: `rayEulerProd T` equals the sum over effective divisors
supported on `T`. -/
theorem rayEulerProd_eq_tsum_supp (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) (T : Finset (Place k F)) (hTS : Disjoint T S)
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card k : ℝ) * t < 1)
    {χ : Multiplicative (RayCl hF S m hm) →* ℂˣ} (hχfin : ∀ c, IsOfFinOrder (χ c)) :
    rayEulerProd hF S m hm T hTS t χ =
      ∑' D : {D : effAway S // D.val.val.support ⊆ T},
        ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ) *
          (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat := by
  classical
  have hq1 : (1 : ℝ) ≤ (Nat.card k : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := k)).ne'
  have ht1 : t < 1 := by nlinarith
  let term : Place k F → ℕ → ℂ := fun P e ↦
    if hP : P ∈ T then
      (((χ (rayPlaceClass hF S m hm P (Finset.disjoint_left.mp hTS hP)) : ℂˣ) : ℂ) *
        (t : ℂ) ^ P.degree) ^ e
    else 0
  have hgeom (P : T) :
      ((1 : ℂ) - ((χ (rayPlaceClass hF S m hm P.val
        (Finset.disjoint_left.mp hTS P.property)) : ℂˣ) : ℂ) * (t : ℂ) ^ P.val.degree)⁻¹ =
      ∑' e : ℕ, term P.val e := by
    have hlt : ‖((χ (rayPlaceClass hF S m hm P.val
        (Finset.disjoint_left.mp hTS P.property)) : ℂˣ) : ℂ) * (t : ℂ) ^ P.val.degree‖ < 1 := by
      rw [norm_mul, norm_unit_eq_one_of_isOfFinOrder (hχfin _), one_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg ht0]
      exact pow_lt_one₀ ht0 ht1
        (Nat.one_le_iff_ne_zero.mp (P.val.one_le_degree_of_isFunctionField hF))
    simpa only [term, P.property, ↓reduceDIte] using (tsum_geometric_of_norm_lt_one hlt).symm
  have hsumm (P : Place k F) (hPT : P ∈ T) : Summable fun e : ℕ ↦ ‖term P e‖ := by
    have hlt : ‖((χ (rayPlaceClass hF S m hm P
        (Finset.disjoint_left.mp hTS hPT)) : ℂˣ) : ℂ) * (t : ℂ) ^ P.degree‖ < 1 := by
      rw [norm_mul, norm_unit_eq_one_of_isOfFinOrder (hχfin _), one_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg ht0]
      exact pow_lt_one₀ ht0 ht1
        (Nat.one_le_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF))
    have hgeom' := summable_geometric_of_lt_one (norm_nonneg _) hlt
    refine hgeom'.congr fun e ↦ ?_
    simp only [term, hPT, ↓reduceDIte, norm_pow]
  rw [rayEulerProd]
  have hprod_eq : ∏ P ∈ T.attach,
      ((1 : ℂ) - ((χ (rayPlaceClass hF S m hm P.val
        (Finset.disjoint_left.mp hTS P.property)) : ℂˣ) : ℂ) * (t : ℂ) ^ P.val.degree)⁻¹ =
      ∑' f : T → ℕ, ∏ P : T,
        (((χ (rayPlaceClass hF S m hm P.val
          (Finset.disjoint_left.mp hTS P.property)) : ℂˣ) : ℂ) * (t : ℂ) ^ P.val.degree) ^
              (f P) := by
    trans ∏ P ∈ T.attach, ∑' e : ℕ, term P.val e
    · exact Finset.prod_congr rfl fun P _ ↦ hgeom P
    · rw [prod_tsum_eq_tsum_prod T term hsumm]
      refine tsum_congr fun f ↦ Finset.prod_congr rfl fun P _ ↦ ?_
      simp only [term, P.property, ↓reduceDIte]
  rw [hprod_eq]
  let equivSupp : (T → ℕ) ≃ {D : effAway S // D.val.val.support ⊆ T} :=
    { toFun := fun f ↦
        let D : Divisor k F := ∑ P : T, (f P : ℤ) • WeilDivisor.ofPoint P.val
        have hDcoeff (Q : Place k F) :
            D.coeff Q = if hQ : Q ∈ T then (f ⟨Q, hQ⟩ : ℤ) else 0 := by
          dsimp only [D]
          rw [coeff_finset_sum]
          by_cases hQT : Q ∈ T
          · simp only [hQT, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨Q, hQT⟩ : T)]
            · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
              simp
            · intro P _ hPQ
              have hne : Q ≠ P.val := fun h ↦ hPQ (Subtype.ext h.symm)
              rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hQT, ↓reduceDIte]
            refine Finset.sum_eq_zero fun P _ ↦ ?_
            have hne : Q ≠ P.val := fun h ↦ hQT (h ▸ P.property)
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
        ⟨⟨⟨D, fun Q hQS ↦ by
            have hQT : Q ∉ T := Finset.disjoint_right.mp hTS hQS
            simp only [hDcoeff Q, hQT, ↓reduceDIte]⟩,
          (WeilDivisor.nonneg_iff D).mpr fun Q ↦ by
            rw [hDcoeff Q]; split_ifs <;> positivity⟩,
          fun Q hQ ↦ by
            by_contra hQT
            have hc := WeilDivisor.mem_support_iff.mp hQ
            simp only [hDcoeff Q, hQT, ↓reduceDIte] at hc
            exact hc rfl⟩
      invFun := fun D P ↦ (D.val.val.val.coeff P.val).toNat
      left_inv := fun f ↦ funext fun P ↦ by
        dsimp only
        rw [coeff_finset_sum, Finset.sum_eq_single P]
        · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
          simp
        · intro Q _ hQP
          have hne : P.val ≠ Q.val := fun h ↦ hQP (Subtype.ext h.symm)
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      right_inv := fun D ↦ Subtype.ext (Subtype.ext (Subtype.ext (WeilDivisor.ext fun Q ↦ by
        dsimp only
        rw [coeff_finset_sum]
        by_cases hQT : Q ∈ T
        · rw [Finset.sum_eq_single (⟨Q, hQT⟩ : T)]
          · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
            simp only [mul_one]
            exact Int.toNat_of_nonneg ((WeilDivisor.nonneg_iff _).mp D.val.property Q)
          · intro P _ hPQ
            have hne : Q ≠ P.val := fun h ↦ hPQ (Subtype.ext h.symm)
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · symm
          have hQ0 : D.val.val.val.coeff Q = 0 := by
            by_contra hne
            exact hQT (D.property (WeilDivisor.mem_support_iff.mpr hne))
          rw [hQ0]
          symm
          refine Finset.sum_eq_zero fun P _ ↦ ?_
          have hne : Q ≠ P.val := fun h ↦ hQT (h ▸ P.property)
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]))) }
  rw [← Equiv.tsum_eq equivSupp]
  congr 1
  funext f
  have hD_eq : (equivSupp f).val.val =
      ∑ P : T, (f P) • divAwayOfPoint S P.val (Finset.disjoint_left.mp hTS P.property) := by
    apply Subtype.ext
    change ∑ P : T, (f P : ℤ) • WeilDivisor.ofPoint P.val =
      (divAway S).subtype (∑ P : T, (f P) • divAwayOfPoint S P.val
          (Finset.disjoint_left.mp hTS P.property))
    rw [map_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    simp [coe_divAwayOfPoint]
  have hdeg_eq : (Divisor.degree (equivSupp f).val.val.val).toNat =
      ∑ P : T, f P * P.val.degree := by
    have hdeg : Divisor.degree (equivSupp f).val.val.val =
        ∑ P : T, ((f P * P.val.degree : ℕ) : ℤ) := by
      change Divisor.degree (∑ P : T, (f P : ℤ) • WeilDivisor.ofPoint P.val) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Nat.cast_mul]
    rw [hdeg, ← Nat.cast_sum, Int.toNat_natCast]
  simp_rw [mul_pow]
  rw [hdeg_eq, Finset.prod_mul_distrib]
  congr 1
  · rw [hD_eq]
    have hmk : (QuotientAddGroup.mk
        (∑ P : T, f P • divAwayOfPoint S P.val (Finset.disjoint_left.mp hTS P.property)) :
        RayCl hF S m hm) =
        ∑ P : T, f P • (QuotientAddGroup.mk
          (divAwayOfPoint S P.val (Finset.disjoint_left.mp hTS P.property)) : RayCl hF S m hm) := by
      change QuotientAddGroup.mk' (rayPrincipalSubgroup hF S m hm) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      exact map_nsmul (QuotientAddGroup.mk' (rayPrincipalSubgroup hF S m hm)) _ _
    rw [hmk, ofAdd_sum, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
    rfl
  · rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [← pow_mul, mul_comm]

/-- Finite Euler products over `placesAwayLe hF S N` converge to `rayLSeries` as `N → ∞`. -/
theorem tendsto_rayEulerProd_rayLSeries (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) {t : ℝ} (ht0 : 0 ≤ t)
    (htq : (Nat.card k : ℝ) * t < 1) {χ : Multiplicative (RayCl hF S m hm) →* ℂˣ}
    (hχfin : ∀ c, IsOfFinOrder (χ c)) :
    Tendsto (fun N : ℕ ↦ rayEulerProd hF S m hm (placesAwayLe hF S N)
      (Finset.disjoint_left.mpr fun P hP ↦ ((mem_placesAwayLe_iff hF S N P).mp hP).2) t χ)
      atTop (nhds (rayLSeries hF S m hm t χ)) := by
  classical
  have hsumL := summable_rayLSeries hF S m hm ht0 htq hχfin
  have hsumZ := summable_rayZetaAway hF S ht0 htq
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun N : ℕ ↦ ∑' n : {n : ℕ // N < n},
      (Nat.card (effAwayDeg S n.val) : ℝ) * t ^ n.val) atTop (nhds 0) := by
    have hsum_nat : Summable fun n : ℕ ↦ (Nat.card (effAwayDeg S n) : ℝ) * t ^ n :=
      summable_natCard_effAwayDeg hF S ht0 htq
    have hsub := hsum_nat.hasSum.tendsto_sum_nat
    have hdiff : Tendsto (fun N : ℕ ↦
        (∑' n : ℕ, (Nat.card (effAwayDeg S n) : ℝ) * t ^ n) -
          ∑ n ∈ Finset.range (N + 1), (Nat.card (effAwayDeg S n) : ℝ) * t ^ n)
        atTop (nhds 0) := by
      simpa only [Function.comp_def, sub_self] using
        ((tendsto_const_nhds (x := ∑' n : ℕ, (Nat.card (effAwayDeg S n) : ℝ) * t ^ n)).sub
          (hsub.comp (tendsto_add_atTop_nat 1)))
    refine hdiff.congr fun N ↦ ?_
    have hsplit := hsum_nat.sum_add_tsum_nat_add (N + 1)
    have hcompl : (∑' n : {n : ℕ // N < n}, (Nat.card (effAwayDeg S n.val) : ℝ) * t ^ n.val) =
        ∑' k : ℕ, (Nat.card (effAwayDeg S (k + (N + 1))) : ℝ) * t ^ (k + (N + 1)) := by
      let eN : ℕ ≃ {n : ℕ // N < n} :=
        { toFun := fun k ↦ ⟨k + (N + 1), by omega⟩
          invFun := fun n ↦ n.val - (N + 1)
          left_inv := fun k ↦ by dsimp only; omega
          right_inv := fun n ↦ Subtype.ext (by dsimp only; have hn := n.property; omega) }
      exact (Equiv.tsum_eq eN _).symm
    rw [hcompl]
    linarith
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨N₀, hN₀⟩ := htail ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let T := placesAwayLe hF S N
  have hTS : Disjoint T S :=
    Finset.disjoint_left.mpr fun P hP ↦ ((mem_placesAwayLe_iff hF S N P).mp hP).2
  rw [dist_eq_norm, rayEulerProd_eq_tsum_supp hF S m hm T hTS ht0 htq hχfin]
  let p : Set (effAway S) := {D | D.val.val.support ⊆ T}
  let fL : effAway S → ℂ := fun D ↦
    ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val)) : ℂˣ) : ℂ) *
      (t : ℂ) ^ (Divisor.degree D.val.val).toNat
  have hp_sum : Summable (fL ∘ (Subtype.val : p → effAway S)) :=
    hsumL.comp_injective Subtype.val_injective
  have hpc_sum : Summable (fL ∘ (Subtype.val : (pᶜ : Set (effAway S)) → effAway S)) :=
    hsumL.comp_injective Subtype.val_injective
  have hsplit := hp_sum.tsum_add_tsum_compl (s := p) hpc_sum
  have hdiff_eq : (∑' D : p, ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ) *
      (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat) - rayLSeries hF S m hm t χ =
      -(∑' D : (pᶜ : Set (effAway S)),
        ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ) *
          (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat) := by
    rw [rayLSeries, ← hsplit]
    ring
  change ‖(∑' D : p, ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ) *
      (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat) - rayLSeries hF S m hm t χ‖ < ε
  rw [hdiff_eq, norm_neg]
  have hnorm_le : ‖∑' D : (pᶜ : Set (effAway S)),
      ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ) *
        (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat‖ ≤
      ∑' D : (pᶜ : Set (effAway S)), t ^ (Divisor.degree D.val.val.val).toNat := by
    have hnorm_eq : ∀ D : (pᶜ : Set (effAway S)),
        ‖((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ) *
          (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat‖ =
              t ^ (Divisor.degree D.val.val.val).toNat :=
      fun D ↦ by
        rw [norm_mul, norm_unit_eq_one_of_isOfFinOrder (hχfin _), one_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg ht0]
    have hpc_norm_sum : Summable (fun D : (pᶜ : Set (effAway S)) ↦
        ‖((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ) *
          (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat‖) :=
      (hsumZ.comp_injective Subtype.val_injective).congr fun D ↦ (hnorm_eq D).symm
    exact (norm_tsum_le_tsum_norm hpc_norm_sum).trans (le_of_eq (tsum_congr hnorm_eq))
  let qSet : Set (effAway S) := {D | N < (Divisor.degree D.val.val).toNat}
  have hsub_deg : pᶜ ⊆ qSet := by
    intro D hD
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, p, qSet] at hD ⊢
    by_contra hle
    push Not at hle
    apply hD
    intro P hP
    rw [mem_placesAwayLe_iff]
    refine ⟨?_, fun hPS ↦ ?_⟩
    · have hc := WeilDivisor.mem_support_iff.mp hP
      have hd := Divisor.degree_le_degree_of_coeff_ne_zero D.property hc
      have h0 := Divisor.degree_nonneg D.property
      omega
    · exact WeilDivisor.mem_support_iff.mp hP (D.val.property P hPS)
  have hle_tail : (∑' D : (pᶜ : Set (effAway S)), t ^ (Divisor.degree D.val.val.val).toNat) ≤
      ∑' n : {n : ℕ // N < n}, (Nat.card (effAwayDeg S n.val) : ℝ) * t ^ n.val := by
    have hsumZ_pc : Summable (fun D : (pᶜ : Set (effAway S)) ↦
        t ^ (Divisor.degree D.val.val.val).toNat) :=
      hsumZ.comp_injective Subtype.val_injective
    have hsumZ_q : Summable (fun D : qSet ↦ t ^ (Divisor.degree D.val.val.val).toNat) :=
      hsumZ.comp_injective Subtype.val_injective
    have h1 : (∑' D : (pᶜ : Set (effAway S)), t ^ (Divisor.degree D.val.val.val).toNat) ≤
        ∑' D : qSet, t ^ (Divisor.degree D.val.val.val).toNat :=
      hsumZ_pc.tsum_le_tsum_of_inj (Set.inclusion hsub_deg)
        (Set.inclusion_injective hsub_deg) (fun _ _ ↦ pow_nonneg ht0 _) (fun _ ↦ le_rfl) hsumZ_q
    refine h1.trans (le_of_eq ?_)
    let eGT : (Σ n : {n : ℕ // N < n}, effAwayDeg S n.val) ≃ qSet :=
      { toFun := fun q ↦ ⟨q.2.val, by
          change N < (Divisor.degree q.2.val.val.val).toNat
          rw [q.2.property]
          exact q.1.property⟩
        invFun := fun D ↦ ⟨⟨(Divisor.degree D.val.val.val).toNat, D.property⟩, ⟨D.val, rfl⟩⟩
        left_inv := fun ⟨⟨n, hn⟩, ⟨D, hD⟩⟩ ↦ by
          dsimp only at hD ⊢
          subst hD
          rfl
        right_inv := fun _ ↦ rfl }
    have hsumGT : Summable (fun q : Σ n : {n : ℕ // N < n}, effAwayDeg S n.val ↦
        t ^ (Divisor.degree q.2.val.val.val).toNat) :=
      (eGT.summable_iff).mpr hsumZ_q
    have hfib (n : {n : ℕ // N < n}) :
        Summable fun D : effAwayDeg S n.val ↦ t ^ (Divisor.degree D.val.val.val).toNat := by
      have _ : Finite (effAwayDeg S n.val) := finite_effAwayDeg hF S n.val
      have _ : Fintype (effAwayDeg S n.val) := Fintype.ofFinite _
      exact (hasSum_fintype _).summable
    rw [← Equiv.tsum_eq eGT]
    refine (hsumGT.tsum_sigma' hfib).trans ?_
    congr 1
    funext n
    have _ : Finite (effAwayDeg S n.val) := finite_effAwayDeg hF S n.val
    have _ : Fintype (effAwayDeg S n.val) := Fintype.ofFinite _
    rw [tsum_fintype, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun D _ ↦ by simp only [D.property]
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hlt
  linarith

/-- Real finite Euler products converge to `rayZetaAway`. -/
theorem tendsto_rayZetaEulerProd_rayZetaAway (hF : IsFunctionField k F) (S : Finset (Place k F))
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card k : ℝ) * t < 1) :
    Tendsto (fun N : ℕ ↦ rayZetaEulerProd (placesAwayLe hF S N) t)
      atTop (nhds (rayZetaAway S t)) := by
  have h1 := tendsto_rayEulerProd_rayLSeries hF S (fun _ ↦ 1) (fun _ _ ↦ le_rfl) ht0 htq
    (χ := 1) (fun _ ↦ IsOfFinOrder.one)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h1
  refine hre.congr' (Eventually.of_forall fun N ↦ ?_) |>.trans_eq ?_
  · dsimp only [Function.comp_apply, rayEulerProd, rayZetaEulerProd]
    have hcoe : (∏ P ∈ (placesAwayLe hF S N).attach,
        ((1 : ℂ) - ((1 : ℂˣ) : ℂ) * (t : ℂ) ^ P.val.degree)⁻¹) =
        ((∏ P ∈ placesAwayLe hF S N, (1 - t ^ P.degree)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod,
        ← (placesAwayLe hF S N).prod_attach (fun P ↦ (((1 - t ^ P.degree)⁻¹ : ℝ) : ℂ))]
      refine Finset.prod_congr rfl fun P _ ↦ ?_
      simp
    have heq : (∏ P ∈ (placesAwayLe hF S N).attach,
        ((1 : ℂ) - (((1 : Multiplicative (RayCl hF S (fun _ ↦ 1) (fun _ _ ↦ le_rfl)) →* ℂˣ)
          (rayPlaceClass hF S (fun _ ↦ 1) (fun _ _ ↦ le_rfl) P.val
            ((mem_placesAwayLe_iff hF S N P.val).mp P.property).2) : ℂˣ) : ℂ) *
          (t : ℂ) ^ P.val.degree)⁻¹) =
        ((∏ P ∈ placesAwayLe hF S N, (1 - t ^ P.degree)⁻¹ : ℝ) : ℂ) := by
      simpa only [MonoidHom.one_apply] using hcoe
    rw [heq, Complex.ofReal_re]
  · rw [rayLSeries, rayZetaAway]
    have hcoe : (∑' D : effAway S,
        (((1 : Multiplicative (RayCl hF S (fun _ ↦ 1) (fun _ _ ↦ le_rfl)) →* ℂˣ)
          (Multiplicative.ofAdd (QuotientAddGroup.mk D.val)) : ℂˣ) : ℂ) *
          (t : ℂ) ^ (Divisor.degree D.val.val).toNat) =
        ((∑' D : effAway S, t ^ (Divisor.degree D.val.val).toNat : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun D ↦ ?_
      simp
    rw [hcoe, Complex.ofReal_re]

/-- Uniform boundedness of `rayLSeries t χ` on `[0, |k|⁻¹)` for any nontrivial finite-order
character `χ ≠ 1` when `S` is nonempty and `m P ≥ 1`. -/
theorem exists_norm_rayLSeries_le_of_ne_one (hF : IsFunctionField k F) {S : Finset (Place k F)}
    (hS : S.Nonempty) (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P)
    {χ : Multiplicative (RayCl hF S m hm) →* ℂˣ} (hχfin : ∀ c, IsOfFinOrder (χ c))
    (hχne : χ ≠ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → (Nat.card k : ℝ) * t < 1 →
      ‖rayLSeries hF S m hm t χ‖ ≤ B := by
  classical
  obtain ⟨γ₀, d₀, hRR⟩ := exists_forall_dim_eq_degree_sub hF
  obtain ⟨δ, g₀, hδpos, hg₀, hδdvd⟩ := exists_pos_rayDeg_gen hF S m hm
  have _ : Finite (rayDeg hF S m hm).ker := finite_ker_rayDeg hF S m hm
  have _ : Fintype (rayDeg hF S m hm).ker := Fintype.ofFinite _
  let M : Divisor k F := rayModulus S m
  let N₀ : ℕ := (max 0 (d₀ + Divisor.degree M)).toNat
  let q : ℝ := (Nat.card k : ℝ)
  have hqpos : 0 < q := by
    change (0 : ℝ) < (Nat.card k : ℝ)
    exact_mod_cast Nat.card_pos (α := k)
  let B₀ : ℝ := ∑ n ∈ Finset.range N₀, ‖rayLSeriesCoeff hF S m hm χ n‖
  have hcoeff_large (n : ℕ) (hn : N₀ ≤ n) :
      rayLSeriesCoeff hF S m hm χ n =
        if hdiv : δ ∣ n then
          ((Nat.card k ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat : ℕ) : ℂ) *
            ((χ (Multiplicative.ofAdd ((n / δ : ℕ) • g₀)) : ℂˣ) : ℂ) *
            ∑ x : (rayDeg hF S m hm).ker, ((χ (Multiplicative.ofAdd x.val) : ℂˣ) : ℂ)
        else 0 := by
    have hn_int : d₀ + Divisor.degree M ≤ (n : ℤ) := by omega
    by_cases hdiv : δ ∣ n
    · simp only [hdiv, ↓reduceDIte]
      let c₀ : RayCl hF S m hm := (n / δ : ℕ) • g₀
      have hc₀ : rayDeg hF S m hm c₀ = n := by
        rw [map_nsmul, hg₀, nsmul_eq_mul]
        exact_mod_cast Nat.div_mul_cancel hdiv
      let fiberCls : Set (RayCl hF S m hm) := {c | rayDeg hF S m hm c = n}
      let eCls : (rayDeg hF S m hm).ker ≃ fiberCls :=
        { toFun := fun x ↦ ⟨c₀ + x.val, by
            change rayDeg hF S m hm (c₀ + x.val) = n
            rw [map_add, hc₀, AddMonoidHom.mem_ker.mp x.property, add_zero]⟩
          invFun := fun c ↦ ⟨c.val - c₀, by
            rw [AddMonoidHom.mem_ker, map_sub, c.property, hc₀, sub_self]⟩
          left_inv := fun x ↦ Subtype.ext (add_sub_cancel_left c₀ x.val)
          right_inv := fun c ↦ Subtype.ext (add_sub_cancel c₀ c.val) }
      have _ : Fintype fiberCls := Fintype.ofEquiv _ eCls
      have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
      have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
      let eSig : effAwayDeg S n ≃ Σ c : fiberCls, rayEffSet hF S m hm c.val :=
        { toFun := fun D ↦ ⟨⟨QuotientAddGroup.mk D.val.val, by
            change rayDeg hF S m hm (QuotientAddGroup.mk D.val.val) = n
            rw [rayDeg_mk]
            have h0 : 0 ≤ Divisor.degree D.val.val.val := Divisor.degree_nonneg D.val.property
            have hdn := D.property
            omega⟩, ⟨D.val.val, ⟨D.val.property, rfl⟩⟩⟩
          invFun := fun p ↦ ⟨⟨p.2.val, p.2.property.1⟩, by
            have hdeg : Divisor.degree p.2.val.val = n := by
              have h1 : rayDeg hF S m hm p.1.val = n := p.1.property
              rw [← p.2.property.2, rayDeg_mk] at h1
              exact h1
            rw [hdeg, Int.toNat_natCast]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨c, hc⟩, ⟨D, ⟨hD0, hDc⟩⟩⟩ ↦ by cases hDc; rfl }
      have _ : Finite (Σ c : fiberCls, rayEffSet hF S m hm c.val) := Finite.of_equiv _ eSig
      have _ (c : fiberCls) : Finite (rayEffSet hF S m hm c.val) :=
        Finite.of_injective (fun x ↦ (⟨c, x⟩ : Σ c : fiberCls, rayEffSet hF S m hm c.val))
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
      have _ (c : fiberCls) : Fintype (rayEffSet hF S m hm c.val) := Fintype.ofFinite _
      rw [rayLSeriesCoeff]
      trans ∑ p : Σ c : fiberCls, rayEffSet hF S m hm c.val,
          ((χ (Multiplicative.ofAdd p.1.val) : ℂˣ) : ℂ)
      · refine (Finset.sum_congr (s₂ := Finset.univ) (by ext x; simp) fun _ _ ↦ rfl).trans ?_
        exact Fintype.sum_equiv eSig
          (fun D : effAwayDeg S n ↦
            ((χ (Multiplicative.ofAdd (QuotientAddGroup.mk D.val.val)) : ℂˣ) : ℂ))
          (fun p : Σ c : fiberCls, rayEffSet hF S m hm c.val ↦
            ((χ (Multiplicative.ofAdd p.1.val) : ℂˣ) : ℂ))
          fun D ↦ rfl
      · rw [Fintype.sum_sigma]
        have hinner (c : fiberCls) :
            ∑ _D : rayEffSet hF S m hm c.val, ((χ (Multiplicative.ofAdd c.val) : ℂˣ) : ℂ) =
              ((Nat.card k ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat : ℕ) : ℂ) *
                ((χ (Multiplicative.ofAdd c.val) : ℂˣ) : ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
            natCard_effAway_deg_eq hF hS m hm hRR hn_int c.val c.property]
        simp_rw [hinner, ← Finset.mul_sum]
        rw [mul_assoc]
        congr 1
        rw [← Fintype.sum_equiv eCls _ _ fun x ↦ rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [eCls, Equiv.coe_fn_mk, ofAdd_add, map_mul, Units.val_mul]
        rfl
    · simp only [hdiv, ↓reduceDIte]
      rw [rayLSeriesCoeff]
      have hempty : IsEmpty (effAwayDeg S n) := ⟨fun D ↦ by
        have hdvd := hδdvd (QuotientAddGroup.mk D.val.val)
        have h0 : 0 ≤ Divisor.degree D.val.val.val := Divisor.degree_nonneg D.val.property
        have hdn := D.property
        rw [rayDeg_mk] at hdvd
        have h1 : (δ : ℤ) ∣ (n : ℤ) := by
          have : Divisor.degree D.val.val.val = n := by omega
          rwa [this] at hdvd
        exact hdiv (Int.ofNat_dvd.mp h1)⟩
      exact Finset.sum_eq_zero fun D _ ↦ (hempty.false D).elim
  by_cases hker : ∃ x : (rayDeg hF S m hm).ker, χ (Multiplicative.ofAdd x.val) ≠ 1
  · let ψ : Multiplicative (rayDeg hF S m hm).ker →* ℂˣ :=
      χ.comp (AddMonoidHom.toMultiplicative (rayDeg hF S m hm).ker.subtype)
    have hψne : ψ ≠ 1 := by
      obtain ⟨x, hx⟩ := hker
      intro h1
      exact hx (DFunLike.congr_fun h1 (Multiplicative.ofAdd x))
    have hsum0 : ∑ x : (rayDeg hF S m hm).ker, ((χ (Multiplicative.ofAdd x.val) : ℂˣ) : ℂ) = 0 := by
      have h := sum_char_eq_zero_of_ne_one ψ hψne
      exact (Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ ↦ rfl).trans h
    refine ⟨B₀, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun t ht0 htq ↦ ?_⟩
    rw [rayLSeries_eq_tsum_deg hF S m hm ht0 htq hχfin]
    have hfin : (∑' n : ℕ, rayLSeriesCoeff hF S m hm χ n * (t : ℂ) ^ n) =
        ∑ n ∈ Finset.range N₀, rayLSeriesCoeff hF S m hm χ n * (t : ℂ) ^ n := by
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [hcoeff_large n hn]
      split_ifs <;> simp [hsum0]
    rw [hfin]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    have hq1 : (1 : ℝ) ≤ q := by
      change (1 : ℝ) ≤ (Nat.card k : ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := k)).ne'
    have ht1 : t ≤ 1 := by nlinarith
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0 ht1)
  · push Not at hker
    let ζ : ℂ := ((χ (Multiplicative.ofAdd g₀) : ℂˣ) : ℂ)
    have hζnorm : ‖ζ‖ = 1 := norm_unit_eq_one_of_isOfFinOrder (hχfin _)
    have hζne : ζ ≠ 1 := by
      intro hζ1
      apply hχne
      refine MonoidHom.ext fun c ↦ ?_
      obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective c
      obtain ⟨r, hr⟩ := hδdvd c
      have hdiff : c - r • g₀ ∈ (rayDeg hF S m hm).ker := by
        rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hg₀, zsmul_eq_mul, Int.cast_id, hr]
        ring
      have hc : c = r • g₀ + (c - r • g₀) := by abel
      have hu1 : χ (Multiplicative.ofAdd g₀) = 1 := Units.ext hζ1
      have hval : χ (Multiplicative.ofAdd c) = 1 := by
        rw [hc, ofAdd_add, map_mul, hker ⟨c - r • g₀, hdiff⟩, mul_one, ofAdd_zsmul, map_zpow,
          hu1, one_zpow]
      exact hval.trans (MonoidHom.one_apply _).symm
    obtain ⟨cζ, hcζpos, hcζ⟩ := norm_one_sub_mul_ge hζnorm hζne
    let k₀ : ℕ := (N₀ + δ - 1) / δ + 1
    have hk₀_le : N₀ ≤ k₀ * δ := by
      have h1 := Nat.div_add_mod (N₀ + δ - 1) δ
      have h2 := Nat.mod_lt (N₀ + δ - 1) hδpos
      have h3 : k₀ * δ = δ * ((N₀ + δ - 1) / δ) + δ := by dsimp only [k₀]; ring
      omega
    let hR : ℕ := Fintype.card (rayDeg hF S m hm).ker
    let B₁ : ℝ := ∑ n ∈ Finset.range (k₀ * δ), ‖rayLSeriesCoeff hF S m hm χ n‖
    let scale : ℝ := (hR : ℝ) * q ^ (max 0 (-(Divisor.degree M + γ₀))).toNat / cζ
    refine ⟨B₁ + scale, by positivity, fun t ht0 htq ↦ ?_⟩
    rw [rayLSeries_eq_tsum_deg hF S m hm ht0 htq hχfin]
    have hsum_deg : Summable fun n : ℕ ↦ rayLSeriesCoeff hF S m hm χ n * (t : ℂ) ^ n := by
      have h1 := (((effAwaySigmaEquiv S).summable_iff).mpr
        (summable_rayLSeries hF S m hm ht0 htq hχfin)).sigma
      refine h1.congr fun n ↦ ?_
      have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hF S n
      have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
      rw [tsum_fintype, rayLSeriesCoeff, Finset.sum_mul]
      refine Finset.sum_congr (by ext x; simp) fun D _ ↦ ?_
      dsimp only [Function.comp_apply, effAwaySigmaEquiv, Equiv.coe_fn_mk]
      rw [D.property]
    rw [← hsum_deg.sum_add_tsum_nat_add (k₀ * δ)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      have hq1 : (1 : ℝ) ≤ q := by
        change (1 : ℝ) ≤ (Nat.card k : ℝ)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := k)).ne'
      have ht1 : t ≤ 1 := by nlinarith
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0 ht1)
    · let w : ℂ := ((q * t) ^ δ : ℝ) * ζ
      have hwnorm : ‖w‖ < 1 := by
        dsimp only [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hζnorm, mul_one]
        exact pow_lt_one₀ (by positivity) htq hδpos.ne'
      have hker_sum :
          (∑ x : (rayDeg hF S m hm).ker, ((χ (Multiplicative.ofAdd x.val) : ℂˣ) : ℂ)) = hR := by
        simp [hker, hR]
      have hconst_nonneg : ∀ j : ℕ, 0 ≤ ((k₀ * δ : ℤ) + (j * δ : ℤ) - Divisor.degree M - γ₀) := by
        intro j
        obtain ⟨Dc, hDc⟩ : ∃ Dc : divAway S, Divisor.degree Dc.val = k₀ * δ := by
          obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective ((k₀ : ℕ) • g₀)
          refine ⟨D, ?_⟩
          have := congrArg (rayDeg hF S m hm) hD
          rw [rayDeg_mk, map_nsmul, hg₀, nsmul_eq_mul] at this
          exact this
        have hdim_nn := hRR (Dc.val - M) (by rw [Divisor.degree_sub, hDc]; omega)
        have hdim0 : 0 ≤ (Divisor.dim (Dc.val - M) : ℤ) := Nat.cast_nonneg _
        have hj0 : 0 ≤ (j : ℤ) * (δ : ℤ) := by positivity
        rw [Divisor.degree_sub, hDc] at hdim_nn
        omega
      have htail_eq :
          (∑' i : ℕ, rayLSeriesCoeff hF S m hm χ (i + k₀ * δ) * (t : ℂ) ^ (i + k₀ * δ)) =
            (hR : ℂ) * ((q : ℂ) ^ (-(Divisor.degree M + γ₀))) *
              ((q * t : ℂ) ^ (k₀ * δ) * ζ ^ k₀) * (1 - w)⁻¹ := by
        have hstep1 :
            (∑' i : ℕ, rayLSeriesCoeff hF S m hm χ (i + k₀ * δ) * (t : ℂ) ^ (i + k₀ * δ)) =
              ∑' j : ℕ, rayLSeriesCoeff hF S m hm χ (j * δ + k₀ * δ) *
                (t : ℂ) ^ (j * δ + k₀ * δ) := by
          have hmul_inj : Function.Injective (fun j : ℕ ↦ j * δ) :=
            fun a b h ↦ Nat.eq_of_mul_eq_mul_right hδpos h
          refine (hmul_inj.tsum_eq (f := fun i ↦
            rayLSeriesCoeff hF S m hm χ (i + k₀ * δ) * (t : ℂ) ^ (i + k₀ * δ)) ?_).symm
          refine Function.support_subset_iff'.2 fun i hi ↦ ?_
          have hnd : ¬ δ ∣ i + k₀ * δ := by
            intro hdiv
            have hdiv_i : δ ∣ i := (Nat.dvd_add_left (dvd_mul_left δ k₀)).mp hdiv
            obtain ⟨j, rfl⟩ := hdiv_i
            exact hi ⟨j, mul_comm j δ⟩
          simp only [hcoeff_large (i + k₀ * δ) (by omega), hnd, ↓reduceDIte, zero_mul]
        rw [hstep1]
        have hterm (j : ℕ) :
            rayLSeriesCoeff hF S m hm χ (j * δ + k₀ * δ) * (t : ℂ) ^ (j * δ + k₀ * δ) =
              ((hR : ℂ) * ((q : ℂ) ^ (-(Divisor.degree M + γ₀))) *
                ((q * t : ℂ) ^ (k₀ * δ) * ζ ^ k₀)) * w ^ j := by
          have hdiv : δ ∣ j * δ + k₀ * δ := ⟨j + k₀, by ring⟩
          have hquot : (j * δ + k₀ * δ) / δ = j + k₀ := by
            rw [← add_mul, Nat.mul_div_cancel _ hδpos]
          rw [hcoeff_large _ (by omega)]
          simp only [hdiv, ↓reduceDIte, hquot, hker_sum]
          have hχpow : ((χ (Multiplicative.ofAdd ((j + k₀ : ℕ) • g₀)) : ℂˣ) : ℂ) =
              ζ ^ (j + k₀) := by
            rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
          rw [hχpow, Nat.cast_pow]
          have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
          have hnn := hconst_nonneg j
          have hpow_zpow : ((q : ℂ) ^ ((j * δ + k₀ * δ : ℤ) - Divisor.degree M - γ₀).toNat) =
              (q : ℂ) ^ (-(Divisor.degree M + γ₀)) * (q : ℂ) ^ (j * δ + k₀ * δ) := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_natCast, ← zpow_add₀ hqne]
            congr 1; omega
          have hcast : ((Nat.card k : ℂ) ^
              (((j * δ + k₀ * δ : ℕ) : ℤ) - Divisor.degree M - γ₀).toNat) =
              (q : ℂ) ^ (-(Divisor.degree M + γ₀)) * (q : ℂ) ^ (j * δ + k₀ * δ) := by
            simpa only [q, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_mul] using hpow_zpow
          rw [hcast]
          dsimp only [w]
          simp only [Complex.ofReal_pow, Complex.ofReal_mul, mul_pow, ← pow_mul, pow_add]
          rw [mul_comm δ j]
          ring
        simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hwnorm]
      rw [htail_eq]
      have hq1 : (1 : ℝ) ≤ q := by
        change (1 : ℝ) ≤ (Nat.card k : ℝ)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := k)).ne'
      have hzpow_le : ‖(q : ℂ) ^ (-(Divisor.degree M + γ₀))‖ ≤
          q ^ (max 0 (-(Divisor.degree M + γ₀))).toNat := by
        rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hqpos.le, ← zpow_natCast]
        exact zpow_le_zpow_right₀ hq1 (by omega)
      have hqt_le : ‖((q * t : ℂ) ^ (k₀ * δ))‖ ≤ 1 := by
        rw [norm_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) htq.le
      have hinv_le : ‖(1 - w)⁻¹‖ ≤ cζ⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ hcζpos (hcζ ((q * t) ^ δ) (by positivity))
      have hζk : ‖ζ ^ k₀‖ = 1 := by rw [norm_pow, hζnorm, one_pow]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hζk, mul_one, Complex.norm_natCast]
      have h1 : (hR : ℝ) * ‖(q : ℂ) ^ (-(Divisor.degree M + γ₀))‖ *
          ‖(q * t : ℂ) ^ (k₀ * δ)‖ * ‖(1 - w)⁻¹‖ ≤
          (hR : ℝ) * q ^ (max 0 (-(Divisor.degree M + γ₀))).toNat * 1 * cζ⁻¹ := by
        gcongr
      have h2 : (hR : ℝ) * q ^ (max 0 (-(Divisor.degree M + γ₀))).toNat * 1 * cζ⁻¹ = scale := by
        dsimp only [scale]; ring
      linarith

/-- First-order pole bounds at `t = |k|⁻¹` for `rayZetaAway S t` (works for any finite `S`,
even `S = ∅`, with no exact-constant-field assumption). -/
theorem exists_rayZetaAway_bounds (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ 0 < cHi ∧
      ∀ t : ℝ, (2 * (Nat.card k : ℝ))⁻¹ ≤ t → (Nat.card k : ℝ) * t < 1 →
        cLo / (1 - (Nat.card k : ℝ) * t) ≤ rayZetaAway S t ∧
        rayZetaAway S t ≤ cHi / (1 - (Nat.card k : ℝ) * t) := by
  classical
  set q : ℝ := (Nat.card k : ℝ)
  have hqpos : 0 < q := by
    change (0 : ℝ) < (Nat.card k : ℝ)
    exact_mod_cast Nat.card_pos (α := k)
  obtain ⟨P₀⟩ := Place.nonempty hF
  let S' : Finset (Place k F) := insert P₀ S
  have hS'ne : S'.Nonempty := Finset.insert_nonempty P₀ S
  let m' : Place k F → ℕ := fun _ ↦ 1
  have hm' : ∀ P ∈ S', 1 ≤ m' P := fun _ _ ↦ le_rfl
  obtain ⟨γ₀, d₀, hRR⟩ := exists_forall_dim_eq_degree_sub hF
  obtain ⟨δ, g₀, hδpos, hg₀, _⟩ := exists_pos_rayDeg_gen hF S' m' hm'
  let M : Divisor k F := rayModulus S' m'
  let k₀ : ℕ := ((max 0 (d₀ + Divisor.degree M)).toNat + δ - 1) / δ + 1
  have hk₀_le : d₀ + Divisor.degree M ≤ (k₀ * δ : ℤ) := by
    have hnat : (max 0 (d₀ + Divisor.degree M)).toNat ≤ k₀ * δ := by
      have h1 := Nat.div_add_mod ((max 0 (d₀ + Divisor.degree M)).toNat + δ - 1) δ
      have h2 := Nat.mod_lt ((max 0 (d₀ + Divisor.degree M)).toNat + δ - 1) hδpos
      have h3 : k₀ * δ = δ * (((max 0 (d₀ + Divisor.degree M)).toNat + δ - 1) / δ) + δ := by
        dsimp only [k₀]; ring
      omega
    have hint : ((max 0 (d₀ + Divisor.degree M)).toNat : ℤ) ≤ ((k₀ * δ : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hnat
    push_cast at hint
    omega
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_card_effAwayDeg_le_any hF S
  let cHi : ℝ := C₀ + 1
  have hcHi : 0 < cHi := by linarith
  have hcHi_le (n : ℕ) : (Nat.card (effAwayDeg S n) : ℝ) ≤ cHi * q ^ n :=
    (hC₀ n).trans (by nlinarith [pow_nonneg hqpos.le n])
  let cLo : ℝ := q ^ (-(Divisor.degree M + γ₀)) * (1 / 2 : ℝ) ^ (k₀ * δ) / (δ : ℝ)
  have hcLo : 0 < cLo := by positivity
  refine ⟨cLo, cHi, hcLo, hcHi, fun t htlo htq ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) htlo
  have hqt_half : (1 / 2 : ℝ) ≤ q * t := by
    have h := mul_le_mul_of_nonneg_left htlo hqpos.le
    have hcalc : q * (2 * q)⁻¹ = 1 / 2 := by field_simp [hqpos.ne']
    linarith
  have hsumZ := summable_rayZetaAway hF S ht0 htq
  have hsumZ' := summable_rayZetaAway hF S' ht0 htq
  constructor
  · let incl : effAway S' → effAway S :=
      fun D ↦ ⟨⟨D.val.val, fun P hPS ↦ D.val.property P (Finset.mem_insert_of_mem hPS)⟩, D.property⟩
    have hincl_inj : Function.Injective incl :=
      fun D₁ D₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : effAway S ↦ x.val.val) h))
    have hle_S : rayZetaAway S' t ≤ rayZetaAway S t :=
      hsumZ'.tsum_le_tsum_of_inj incl hincl_inj (fun _ _ ↦ pow_nonneg ht0 _) (fun _ ↦ le_rfl) hsumZ
    rw [rayZetaAway_eq_tsum_deg hF S' ht0 htq] at hle_S
    have hsum_deg' : Summable fun n : ℕ ↦ (Nat.card (effAwayDeg S' n) : ℝ) * t ^ n :=
      summable_natCard_effAwayDeg hF S' ht0 htq
    have hgeom_sum : Summable fun j : ℕ ↦
        q ^ (-(Divisor.degree M + γ₀)) * (1 / 2 : ℝ) ^ (k₀ * δ) * ((q * t) ^ δ) ^ j := by
      refine (summable_geometric_of_lt_one (by positivity)
        (pow_lt_one₀ (by positivity) htq hδpos.ne')).mul_left _
    have hinj_j : Function.Injective (fun j : ℕ ↦ (k₀ + j) * δ) := by
      intro a b h
      have := Nat.eq_of_mul_eq_mul_right hδpos h
      omega
    have hsub_le : (∑' j : ℕ,
        q ^ (-(Divisor.degree M + γ₀)) * (1 / 2 : ℝ) ^ (k₀ * δ) * ((q * t) ^ δ) ^ j) ≤
        ∑' n : ℕ, (Nat.card (effAwayDeg S' n) : ℝ) * t ^ n := by
      refine hgeom_sum.tsum_le_tsum_of_inj (fun j ↦ (k₀ + j) * δ) hinj_j
        (fun _ _ ↦ by positivity) (fun j ↦ ?_) hsum_deg'
      let n : ℕ := (k₀ + j) * δ
      let c : RayCl hF S' m' hm' := (k₀ + j) • g₀
      have hcdeg : rayDeg hF S' m' hm' c = n := by
        dsimp only [n]
        rw [map_nsmul, hg₀, nsmul_eq_mul]; push_cast; ring
      have hcard_ge : Nat.card k ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat ≤
          Nat.card (effAwayDeg S' n) := by
        rw [← natCard_effAway_deg_eq hF hS'ne m' hm' hRR (by
          have hle_n : k₀ * δ ≤ n := Nat.mul_le_mul_right δ (Nat.le_add_right k₀ j)
          have hle_nz : (k₀ * δ : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle_n
          dsimp only [M] at hk₀_le ⊢
          omega) c hcdeg]
        let emb : rayEffSet hF S' m' hm' c → effAwayDeg S' n := fun D ↦
          ⟨⟨D.val, D.property.1⟩, by
            have hdeg : Divisor.degree D.val.val = n := by
              rw [← rayDeg_mk hF S' m' hm' D.val, D.property.2, hcdeg]
            rw [hdeg, Int.toNat_natCast]⟩
        have hemb_inj : Function.Injective emb :=
          fun D₁ D₂ h ↦ Subtype.ext (congrArg (fun x : effAwayDeg S' n ↦ x.val.val) h)
        have _ : Finite (effAwayDeg S' n) := finite_effAwayDeg hF S' n
        exact Nat.card_le_card_of_injective emb hemb_inj
      have hnn : 0 ≤ (n : ℤ) - Divisor.degree M - γ₀ := by
        obtain ⟨Dc, hDc⟩ := QuotientAddGroup.mk_surjective c
        have hDdeg : Divisor.degree Dc.val = n := by
          rw [← rayDeg_mk hF S' m' hm' Dc, hDc, hcdeg]
        have hdim := hRR (Dc.val - M) (by
          rw [Divisor.degree_sub, hDdeg]
          have hle_n : k₀ * δ ≤ n := Nat.mul_le_mul_right δ (Nat.le_add_right k₀ j)
          have hle_nz : (k₀ * δ : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle_n
          omega)
        have hdim0 : 0 ≤ (Divisor.dim (Dc.val - M) : ℤ) := Nat.cast_nonneg _
        rw [Divisor.degree_sub, hDdeg] at hdim
        omega
      have hqpow : q ^ (-(Divisor.degree M + γ₀)) * q ^ n =
          ((Nat.card k ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hnn,
          ← zpow_add₀ hqpos.ne']
        congr 1; omega
      calc q ^ (-(Divisor.degree M + γ₀)) * (1 / 2 : ℝ) ^ (k₀ * δ) * ((q * t) ^ δ) ^ j
          ≤ q ^ (-(Divisor.degree M + γ₀)) * (q * t) ^ (k₀ * δ) * ((q * t) ^ δ) ^ j := by
            gcongr
        _ = q ^ (-(Divisor.degree M + γ₀)) * q ^ n * t ^ n := by
            dsimp only [n]
            rw [mul_assoc (q ^ _), ← pow_mul, ← pow_add, mul_comm δ j, ← add_mul, mul_pow]
            ring
        _ = ((Nat.card k ^ ((n : ℤ) - Divisor.degree M - γ₀).toNat : ℕ) : ℝ) * t ^ n := by
            rw [hqpow]
        _ ≤ (Nat.card (effAwayDeg S' n) : ℝ) * t ^ n := by
            gcongr
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ (by positivity) htq hδpos.ne')] at hsub_le
    have hdenom_le : 1 - (q * t) ^ δ ≤ (δ : ℝ) * (1 - q * t) := by
      have hfactor : 1 - (q * t) ^ δ = (1 - q * t) * ∑ i ∈ Finset.range δ, (q * t) ^ i := by
        have h := geom_sum_mul (q * t) δ
        linarith
      rw [hfactor, mul_comm (δ : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      calc ∑ i ∈ Finset.range δ, (q * t) ^ i
          ≤ ∑ _i ∈ Finset.range δ, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ pow_le_one₀ (by positivity) htq.le
        _ = (δ : ℝ) := by simp
    have hquot_ge : cLo / (1 - q * t) ≤
        q ^ (-(Divisor.degree M + γ₀)) * (1 / 2 : ℝ) ^ (k₀ * δ) * (1 - (q * t) ^ δ)⁻¹ := by
      dsimp only [cLo]
      rw [div_div, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact inv_anti₀ (sub_pos.mpr (pow_lt_one₀ (by positivity) htq hδpos.ne')) hdenom_le
    linarith
  · rw [rayZetaAway_eq_tsum_deg hF S ht0 htq]
    have hgeom : Summable fun n : ℕ ↦ cHi * (q * t) ^ n :=
      (summable_geometric_of_lt_one (by positivity) htq).mul_left cHi
    have hsum_deg : Summable fun n : ℕ ↦ (Nat.card (effAwayDeg S n) : ℝ) * t ^ n :=
      summable_natCard_effAwayDeg hF S ht0 htq
    calc ∑' n : ℕ, (Nat.card (effAwayDeg S n) : ℝ) * t ^ n
        ≤ ∑' n : ℕ, cHi * (q * t) ^ n := by
          refine hsum_deg.tsum_le_tsum (fun n ↦ ?_) hgeom
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcHi_le n) (pow_nonneg ht0 _)
      _ = cHi / (1 - q * t) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) htq, div_eq_mul_inv]

end RayLSeries

end

end TauCeti.FunctionField
