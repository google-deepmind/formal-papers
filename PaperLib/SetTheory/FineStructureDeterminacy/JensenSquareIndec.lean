module

public import Mathlib.SetTheory.Ordinal.Principal
public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareClub

/-!
# Multiplicatively Indecomposable Reduction for Jensen's $\Box_\kappa$

Reduces `Cardinal.HasSquare κ` (via `Cardinal.hasSquare_of_eventually_coherent`) to constructing
an eventually coherent club `E α ⊆ {η < α | Ordinal.IsMultIndec η}` with `otp(E α) < α`
only at limits of multiplicatively indecomposable ordinals `Ordinal.IsMultIndecLim α`
(`α = ω ^ (ω ^ γ)` with `IsSuccLimit γ`).

All other limits of limits (`α = ω * δ` with `IsSuccLimit δ`) fall into three explicit,
globally coherent Cantor-normal-form regimes:
1. `¬ Ordinal.IsPrincipal (· + ·) α`: `cHead α + ζ` for limit `0 < ζ < cTail α`.
2. `Ordinal.IsPrincipal (· + ·) α ∧ ¬ IsMultIndec α`:
   - successor exponent `γ = γ₀ + 1`: `ω ^ γ₀ * (n + 1)` (`n : ℕ`, zero limit points);
   - limit exponent `γ`: `ω ^ (cHead γ + ι)` for `0 < ι < cTail γ`.
3. `IsMultIndec α ∧ ¬ IsMultIndecLim α` (`α = ω ^ (ω ^ (γ₀ + 1))`):
   `ω ^ (ω ^ γ₀ * (n + 1))` (`n : ℕ`, zero limit points).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Order Ordinal

namespace Ordinal

/-! ### 1. Multiplicative Indecomposability and Its Limit Points -/

/-- `α` is multiplicatively indecomposable (`ω < α` and closed under ordinal multiplication). -/
def IsMultIndec (α : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < α ∧ Ordinal.IsPrincipal (· * ·) α

/-- `α` is a limit of multiplicatively indecomposable ordinals (`α = ω ^ (ω ^ γ)` with
`IsSuccLimit γ`). -/
def IsMultIndecLim (α : Ordinal.{u}) : Prop :=
  IsMultIndec α ∧ ∀ ξ < α, ∃ η < α, ξ < η ∧ IsMultIndec η

theorem isMultIndec_iff_exists_opow_opow {α : Ordinal.{u}} :
    IsMultIndec α ↔
      ∃ γ : Ordinal.{u}, 0 < γ ∧ α = Ordinal.omega0 ^ (Ordinal.omega0 ^ γ) := by
  constructor
  · rintro ⟨hω, hP⟩
    rcases (Ordinal.isPrincipal_mul_iff_le_two_or_omega0_opow_opow.mp hP) with h2 | ⟨γ, hγEq⟩
    · have h2le : (2 : Ordinal.{u}) ≤ Ordinal.omega0 := (Ordinal.natCast_lt_omega0 2).le
      exact False.elim ((lt_of_le_of_lt h2le hω).not_ge h2)
    · dsimp only at hγEq
      subst hγEq
      refine ⟨γ, ?_, rfl⟩
      by_contra h0
      have hγ0 : γ = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hγ0, Ordinal.opow_zero, Ordinal.opow_one] at hω
      exact hω.ne rfl
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨?_, Ordinal.isPrincipal_mul_omega0_opow_opow γ⟩
    have h1 : (1 : Ordinal.{u}) < Ordinal.omega0 ^ γ := by
      simpa using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hγ
    simpa using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr h1

@[simp] theorem not_isMultIndec_zero : ¬ IsMultIndec (0 : Ordinal.{u}) :=
  fun h ↦ (Ordinal.omega0_pos.trans h.1).ne rfl

@[simp] theorem not_isMultIndecLim_zero : ¬ IsMultIndecLim (0 : Ordinal.{u}) :=
  fun h ↦ not_isMultIndec_zero h.1

theorem IsMultIndec.isPrincipal_add {α : Ordinal.{u}} (h : IsMultIndec α) :
    Ordinal.IsPrincipal (· + ·) α := by
  obtain ⟨γ, _, rfl⟩ := isMultIndec_iff_exists_opow_opow.mp h
  exact Ordinal.isPrincipal_add_omega0_opow _

theorem IsMultIndec.omega0_mul_eq {α : Ordinal.{u}} (h : IsMultIndec α) :
    Ordinal.omega0 * α = α := by
  obtain ⟨γ, _, rfl⟩ := isMultIndec_iff_exists_opow_opow.mp h
  exact Ordinal.mul_omega0_opow_opow Ordinal.omega0_pos h.1

theorem IsMultIndec.isSuccLimit {α : Ordinal.{u}} (h : IsMultIndec α) : IsSuccLimit α := by
  rw [← h.omega0_mul_eq]
  exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (Ordinal.omega0_pos.trans h.1)

theorem IsMultIndec.exists_limit_omega0_mul {α : Ordinal.{u}} (h : IsMultIndec α) :
    ∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ :=
  ⟨α, h.isSuccLimit, h.omega0_mul_eq.symm⟩

theorem isMultIndecLim_of_isLimitPoint {S : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hS : ∀ η ∈ S, IsMultIndec η) (hLim : IsLimitPoint S α) : IsMultIndecLim α := by
  have hω : Ordinal.omega0 < α := by
    obtain ⟨η, hηS, _, hηα⟩ := hLim.2 0 hLim.1
    exact (hS η hηS).1.trans hηα
  have hP : Ordinal.IsPrincipal (· * ·) α := by
    intro a b ha hb
    obtain ⟨η, hηS, hmax, hηα⟩ := hLim.2 (max a b) (max_lt ha hb)
    exact ((hS η hηS).2 ((le_max_left a b).trans_lt hmax)
      ((le_max_right a b).trans_lt hmax)).trans hηα
  refine ⟨⟨hω, hP⟩, fun ξ hξ ↦ ?_⟩
  obtain ⟨η, hηS, hξη, hηα⟩ := hLim.2 ξ hξ
  exact ⟨η, hηα, hξη, hS η hηS⟩

private theorem isSuccLimit_of_pos_succ_lt {α : Ordinal.{u}} (h0 : 0 < α)
    (h : ∀ δ < α, Order.succ δ < α) : IsSuccLimit α :=
  Ordinal.isSuccLimit_iff.mpr ⟨h0.ne', Order.isSuccPrelimit_iff_succ_lt.mpr h⟩

theorem isMultIndecLim_iff_exists_opow_opow {α : Ordinal.{u}} :
    IsMultIndecLim α ↔
      ∃ γ : Ordinal.{u}, IsSuccLimit γ ∧ α = Ordinal.omega0 ^ (Ordinal.omega0 ^ γ) := by
  constructor
  · rintro ⟨hM, hLim⟩
    obtain ⟨γ, hγpos, rfl⟩ := isMultIndec_iff_exists_opow_opow.mp hM
    refine ⟨γ, isSuccLimit_of_pos_succ_lt hγpos fun δ hδ ↦ ?_, rfl⟩
    by_contra hEq
    have hδsucc : γ = Order.succ δ := by
      rcases (Order.succ_le_of_lt hδ).eq_or_lt with h1 | h1
      · exact h1.symm
      · exact False.elim (hEq h1)
    have hlt : Ordinal.omega0 ^ (Ordinal.omega0 ^ δ) <
        Ordinal.omega0 ^ (Ordinal.omega0 ^ γ) :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hδ)
    obtain ⟨η, hηlt, hξη, hηM⟩ := hLim _ hlt
    obtain ⟨θ, _, rfl⟩ := isMultIndec_iff_exists_opow_opow.mp hηM
    have hθ1 : δ < θ :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hξη)
    have hθ2 : θ < γ :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hηlt)
    rw [hδsucc] at hθ2
    exact (Order.succ_le_of_lt hθ1).not_gt hθ2
  · rintro ⟨γ, hγLim, rfl⟩
    refine ⟨isMultIndec_iff_exists_opow_opow.mpr ⟨γ, hγLim.bot_lt, rfl⟩,
      fun ξ hξ ↦ ?_⟩
    have h1 : Ordinal.omega0 ^ γ = ⨆ δ : Set.Iio γ, Ordinal.omega0 ^ (δ : Ordinal.{u}) :=
      Ordinal.opow_limit Ordinal.omega0_pos.ne' hγLim
    have hLim' : IsSuccLimit (Ordinal.omega0 ^ γ) :=
      Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hγLim.bot_lt.ne'
    have h2 : Ordinal.omega0 ^ (Ordinal.omega0 ^ γ) =
        ⨆ ζ : Set.Iio (Ordinal.omega0 ^ γ), Ordinal.omega0 ^ (ζ : Ordinal.{u}) :=
      Ordinal.opow_limit Ordinal.omega0_pos.ne' hLim'
    have hEx1 : ∃ ζ : Set.Iio (Ordinal.omega0 ^ γ),
        ξ < Ordinal.omega0 ^ (ζ : Ordinal.{u}) := by
      by_contra hNo; push Not at hNo
      exact hξ.not_ge (h2 ▸ ciSup_le' hNo)
    obtain ⟨⟨ζ, hζ⟩, hξζ⟩ := hEx1
    change ζ < Ordinal.omega0 ^ γ at hζ
    have hEx2 : ∃ δ : Set.Iio γ, ζ < Ordinal.omega0 ^ (δ : Ordinal.{u}) := by
      by_contra hNo; push Not at hNo
      exact hζ.not_ge (h1 ▸ ciSup_le' hNo)
    obtain ⟨⟨δ, hδ⟩, hζδ⟩ := hEx2
    change δ < γ at hδ
    have hδ' : Order.succ δ < γ := hγLim.succ_lt hδ
    refine ⟨Ordinal.omega0 ^ (Ordinal.omega0 ^ Order.succ δ),
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hδ'),
      hξζ.trans ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        (hζδ.trans ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
          (Order.lt_succ δ)))),
      isMultIndec_iff_exists_opow_opow.mpr ⟨Order.succ δ, Order.bot_lt_succ δ, rfl⟩⟩

private theorem add_lt_of_exists_limit_omega0_mul {α ξ : Ordinal.{u}}
    (hLL : ∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) (hξ : ξ < α) :
    ξ + Ordinal.omega0 < α := by
  obtain ⟨δ, hδLim, rfl⟩ := hLL
  have hq : ξ / Ordinal.omega0 < δ := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_pos.ne').mp hξ
  have hq1 : ξ / Ordinal.omega0 + 1 < δ := by
    simpa [Order.succ_eq_add_one] using hδLim.succ_lt hq
  have hq2 : ξ / Ordinal.omega0 + 1 + 1 < δ := by
    simpa [Order.succ_eq_add_one] using hδLim.succ_lt hq1
  have h1 : ξ < Ordinal.omega0 * (ξ / Ordinal.omega0 + 1) := by
    rw [mul_add_one]
    nth_rw 1 [← Ordinal.div_add_mod ξ Ordinal.omega0]
    exact (add_lt_add_iff_left _).mpr (Ordinal.mod_lt ξ Ordinal.omega0_pos.ne')
  have h2 : ξ + Ordinal.omega0 ≤
      Ordinal.omega0 * (ξ / Ordinal.omega0 + 1) + Ordinal.omega0 := by
    gcongr
  have h3 : Ordinal.omega0 * (ξ / Ordinal.omega0 + 1) + Ordinal.omega0 =
      Ordinal.omega0 * (ξ / Ordinal.omega0 + 1 + 1) := (mul_add_one _ _).symm
  exact (h2.trans_eq h3).trans_lt (mul_lt_mul_of_pos_left hq2 Ordinal.omega0_pos)

/-! ### 2. Cantor Head/Tail Decomposition and Order-Type Helpers -/

/-- Cantor head/tail split for any nonzero non-additively-indecomposable ordinal `α`:
writes `α = cHead α + cTail α` where `cHead α = ω ^ log ω α * m` (`1 ≤ m < ω`),
`0 < cTail α ≤ ω ^ log ω α`, and `cTail α < α`. -/
private noncomputable def cHead (α : Ordinal.{u}) : Ordinal.{u} :=
  let γ := Ordinal.log Ordinal.omega0 α
  let b := α / (Ordinal.omega0 ^ γ)
  let r := α % (Ordinal.omega0 ^ γ)
  if 0 < r then Ordinal.omega0 ^ γ * b else Ordinal.omega0 ^ γ * (b - 1)

/-- Cantor tail companion to `cHead`. -/
private noncomputable def cTail (α : Ordinal.{u}) : Ordinal.{u} :=
  let γ := Ordinal.log Ordinal.omega0 α
  let r := α % (Ordinal.omega0 ^ γ)
  if 0 < r then r else Ordinal.omega0 ^ γ

private theorem cHead_add_cTail {α : Ordinal.{u}} (h0 : 0 < α)
    (hNA : ¬ Ordinal.IsPrincipal (· + ·) α) :
    cHead α + cTail α = α ∧ 0 < cTail α ∧ cTail α < α ∧
      (∀ η : Ordinal.{u}, 0 < η → η < cTail α →
        ¬ Ordinal.IsPrincipal (· + ·) (cHead α + η) ∧
        cHead (cHead α + η) = cHead α ∧ cTail (cHead α + η) = η) := by
  set γ := Ordinal.log Ordinal.omega0 α
  set p := Ordinal.omega0 ^ γ
  set b := α / p
  set r := α % p
  have hp_pos : 0 < p := Ordinal.opow_pos γ Ordinal.omega0_pos
  have hp_le : p ≤ α := Ordinal.opow_log_le_self Ordinal.omega0 h0.ne'
  have hlt_succ : α < Ordinal.omega0 ^ (γ + 1) := by
    simpa [Order.succ_eq_add_one] using Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
  have hb_ge1 : 1 ≤ b := (Ordinal.mul_le_iff_le_div hp_pos.ne').mp (by simpa using hp_le)
  have hb_ltω : b < Ordinal.omega0 :=
    (Ordinal.lt_mul_iff_div_lt hp_pos.ne').mp (by rwa [← Ordinal.opow_add_one])
  have hdiv : p * b + r = α := Ordinal.div_add_mod α p
  have hr_lt : r < p := Ordinal.mod_lt α hp_pos.ne'
  have hEqMain : cHead α + cTail α = α ∧ 0 < cTail α ∧ cTail α < α ∧
      ∃ m : Ordinal.{u},
        1 ≤ m ∧ m < Ordinal.omega0 ∧ cHead α = p * m ∧ cTail α ≤ p := by
    by_cases hr : 0 < r
    · refine ⟨by simp [cHead, cTail, γ, p, b, r, hr, hdiv],
        by simp [cTail, γ, p, r, hr],
        by simp only [cTail, γ, p, r, hr, ↓reduceIte]; exact hr_lt.trans_le hp_le,
        b, hb_ge1, hb_ltω, by simp [cHead, γ, p, b, r, hr],
        by simp [cTail, γ, p, r, hr, hr_lt.le]⟩
    · have hr0 : r = 0 := le_antisymm (not_lt.mp hr) zero_le
      have hα_eq : p * b = α := by simpa [hr0] using hdiv
      have hb_ne1 : b ≠ 1 := by
        intro hb1
        rw [hb1, mul_one] at hα_eq
        exact hNA (hα_eq ▸ Ordinal.isPrincipal_add_omega0_opow γ)
      have hb_gt1 : 1 < b := lt_of_le_of_ne hb_ge1 hb_ne1.symm
      obtain ⟨n, hbn⟩ := Ordinal.lt_omega0.mp hb_ltω
      have hn2 : 2 ≤ n := by
        have h1 : (1 : ℕ) < n := by exact_mod_cast (hbn ▸ hb_gt1)
        omega
      have hsub : ((n : Ordinal.{u}) - 1) = ((n - 1 : ℕ) : Ordinal.{u}) := by
        have h1 : (1 : Ordinal.{u}) + ((n - 1 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) := by
          norm_cast; omega
        exact Ordinal.sub_eq_of_add_eq h1
      have hadd1 : (b - 1) + 1 = b := by
        rw [hbn, hsub]; norm_cast; omega
      have hge1 : 1 ≤ b - 1 := by
        rw [hbn, hsub]; exact_mod_cast (show 1 ≤ n - 1 by omega)
      have hltω : b - 1 < Ordinal.omega0 := by
        rw [hbn, hsub]; exact Ordinal.natCast_lt_omega0 _
      have hsum : p * (b - 1) + p = α := by
        rw [← mul_add_one, hadd1, hα_eq]
      have hplt : p < α := by
        rw [← hα_eq]
        simpa using mul_lt_mul_of_pos_left hb_gt1 hp_pos
      refine ⟨by simp [cHead, cTail, γ, p, b, r, hr, hsum],
        by simp [cTail, γ, p, r, hr, hp_pos],
        by simp [cTail, γ, p, r, hr, hplt],
        b - 1, hge1, hltω, by simp [cHead, γ, p, b, r, hr],
        by simp [cTail, γ, p, r, hr]⟩
  obtain ⟨hSum, hTpos, hTlt, m, hm1, hmω, hH_eq, hTle⟩ := hEqMain
  refine ⟨hSum, hTpos, hTlt, fun η hη0 hηT ↦ ?_⟩
  have hηp : η < p := hηT.trans_le hTle
  have hβ_pos : 0 < cHead α + η := lt_of_lt_of_le hη0 le_add_self
  have hβ_ge : p ≤ cHead α + η := by
    rw [hH_eq]
    exact (le_mul_of_one_le_right zero_le hm1).trans le_self_add
  have hβ_lt : cHead α + η < Ordinal.omega0 ^ (γ + 1) := by
    calc cHead α + η < cHead α + cTail α := (add_lt_add_iff_left _).mpr hηT
      _ = α := hSum
      _ < Ordinal.omega0 ^ (γ + 1) := hlt_succ
  have hlog : Ordinal.log Ordinal.omega0 (cHead α + η) = γ := by
    rw [Ordinal.log_eq_iff Ordinal.one_lt_omega0 hβ_pos.ne']
    exact ⟨hβ_ge, by simpa [Order.succ_eq_add_one] using hβ_lt⟩
  have hdiv_eq : (cHead α + η) / p = m := by
    rw [hH_eq, Ordinal.mul_add_div m hp_pos.ne' η, Ordinal.div_eq_zero_of_lt hηp, add_zero]
  have hmod_eq : (cHead α + η) % p = η := by
    rw [hH_eq, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hηp]
  have hNAβ : ¬ Ordinal.IsPrincipal (· + ·) (cHead α + η) := by
    intro hP
    rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hP with h0' | ⟨θ, hθ⟩
    · exact hβ_pos.ne' h0'
    · dsimp only at hθ
      have hθγ : θ = γ := by
        rw [← hlog, ← hθ, Ordinal.log_opow Ordinal.one_lt_omega0]
      rw [hθγ] at hθ
      have h1 : p < cHead α + η := by
        rw [hH_eq]
        exact (le_mul_of_one_le_right zero_le hm1).trans_lt (lt_add_of_pos_right _ hη0)
      exact h1.ne hθ
  refine ⟨hNAβ, ?_, ?_⟩
  · have hcH : ∀ x : Ordinal.{u}, cHead x =
        if 0 < x % (Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x)
        then Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x *
          (x / (Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x))
        else Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x *
          (x / (Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x) - 1) := fun _ ↦ rfl
    rw [hcH (cHead α + η), hlog, show Ordinal.omega0 ^ γ = p from rfl, hdiv_eq, hmod_eq]
    simp only [hη0, ↓reduceIte]
    exact hH_eq.symm
  · simp [cTail, hlog, p, hmod_eq, hη0]

private theorem type_image_strictMono_Iio {β : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    (hf : ∀ x y, x < β → y < β → x < y → f x < f y) :
    Ordinal.type (· < · : (f '' Set.Iio β) → (f '' Set.Iio β) → Prop) ≤
      Ordinal.lift.{u + 1} β := by
  let S : Set Ordinal.{u} := f '' Set.Iio β
  have hEmb :
      ((· < · : S → S → Prop) ↪r (· < · : Set.Iio β → Set.Iio β → Prop)) := by
    classical
    refine ⟨⟨fun x ↦ ⟨Classical.choose x.property, (Classical.choose_spec x.property).1⟩, ?_⟩, ?_⟩
    · intro x y hEq
      have h1 : Classical.choose x.property = Classical.choose y.property :=
          congrArg Subtype.val hEq
      apply Subtype.ext
      rw [← (Classical.choose_spec x.property).2, ← (Classical.choose_spec y.property).2, h1]
    · intro x y
      set a := Classical.choose x.property
      set b := Classical.choose y.property
      have ha : a < β := (Classical.choose_spec x.property).1
      have hb : b < β := (Classical.choose_spec y.property).1
      have hfa : f a = x.val := (Classical.choose_spec x.property).2
      have hfb : f b = y.val := (Classical.choose_spec y.property).2
      change a < b ↔ x.val < y.val
      rw [← hfa, ← hfb]
      constructor
      · exact hf a b ha hb
      · intro hlt
        rcases lt_trichotomy a b with h | heq | h
        · exact h
        · rw [heq] at hlt; exact False.elim (hlt.ne rfl)
        · exact False.elim ((hf b a hb ha h).not_gt hlt)
  calc Ordinal.type (· < · : S → S → Prop)
    _ ≤ Ordinal.type (· < · : Set.Iio β → Set.Iio β → Prop) := hEmb.ordinal_type_le
    _ = Ordinal.lift.{u + 1} β := by rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal]

private theorem type_subset_image_strictMono {A : Set Ordinal.{u}} {β : Ordinal.{u}}
    {f : Ordinal.{u} → Ordinal.{u}}
    (hA : A ⊆ f '' Set.Iio β) (hf : ∀ x y, x < β → y < β → x < y → f x < f y) :
    Ordinal.type (· < · : A → A → Prop) ≤ Ordinal.lift.{u + 1} β := by
  let S : Set Ordinal.{u} := f '' Set.Iio β
  let emb : ((· < · : A → A → Prop) ↪r (· < · : S → S → Prop)) :=
    ⟨⟨fun x ↦ ⟨x.val, hA x.property⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩, Iff.rfl⟩
  exact emb.ordinal_type_le.trans (type_image_strictMono_Iio hf)

private theorem type_omega0_seq {f : ℕ → Ordinal.{u}} (hf : StrictMono f) :
    Ordinal.type (· < · : Set.range f → Set.range f → Prop) ≤
      Ordinal.lift.{u + 1} (Ordinal.omega0 : Ordinal.{u}) := by
  let g : Ordinal.{u} → Ordinal.{u} := fun ξ ↦
    if h : ξ < Ordinal.omega0 then f (Classical.choose (Ordinal.lt_omega0.mp h)) else 0
  have hg_eq : ∀ n : ℕ, g (n : Ordinal.{u}) = f n := fun n ↦ by
    have hlt : (n : Ordinal.{u}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 n
    simp only [g, hlt, ↓reduceDIte]
    have hspec : ((Classical.choose (Ordinal.lt_omega0.mp hlt) : ℕ) : Ordinal.{u}) = n :=
      (Classical.choose_spec (Ordinal.lt_omega0.mp hlt)).symm
    exact congrArg f (Nat.cast_injective hspec)
  have hSub : Set.range f ⊆ g '' Set.Iio Ordinal.omega0 := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, hg_eq n⟩
  exact type_subset_image_strictMono hSub fun x y hx hy hxy ↦ by
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hy
    rw [hg_eq, hg_eq]
    exact hf (by exact_mod_cast hxy)

private theorem not_isLimitPoint_range_strictMono_nat {f : ℕ → Ordinal.{u}} (hf : StrictMono f)
    {α β : Ordinal.{u}} (hSup : ∀ ξ < α, ∃ n : ℕ, ξ ≤ f n) (hβα : β < α) :
    ¬ IsLimitPoint (Set.range f) β := by
  intro hLim
  obtain ⟨n, hn⟩ := hSup β hβα
  have hEx : ∃ m : ℕ, β ≤ f m := ⟨n, hn⟩
  have hm : β ≤ f (Nat.find hEx) := Nat.find_spec hEx
  rcases hm_eq : Nat.find hEx with _ | k
  · rw [hm_eq] at hm
    obtain ⟨y, ⟨j, rfl⟩, _, hyβ⟩ := hLim.2 0 hLim.1
    exact ((hm.trans (hf.monotone (Nat.zero_le j)))).not_gt hyβ
  · rw [hm_eq] at hm
    have hk : f k < β := not_le.mp (Nat.find_min hEx (hm_eq ▸ Nat.lt_succ_self k))
    obtain ⟨y, ⟨j, rfl⟩, hkj, hjβ⟩ := hLim.2 (f k) hk
    have hjk : k < j := hf.lt_iff_lt.mp hkj
    have hle : f (k + 1) ≤ f j := hf.monotone (Nat.succ_le_of_lt hjk)
    exact (hm.trans hle).not_gt hjβ

end Ordinal

namespace Cardinal

open Ordinal

/-! ### 3. Pure Ordinal-Arithmetic Reduction for $\Box_\kappa$ -/

/-- **Pure ordinal-arithmetic reduction for $\Box_\kappa$**: it suffices to construct an
eventually coherent club `E α ⊆ {η < α | IsMultIndec η}` with `otp(E α) < α` only at
ordinals `α ∈ (κ.ord, (succ κ).ord)` satisfying `IsMultIndecLim α`. -/
theorem hasSquare_of_multIndecLim_eventually_coherent {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (E : Ordinal.{u} → Set Ordinal.{u})
    (hEsub : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsMultIndecLim α →
      E α ⊆ Set.Iio α)
    (hEind : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsMultIndecLim α →
      ∀ η ∈ E α, IsMultIndec η)
    (hEunb : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsMultIndecLim α →
      ∀ ξ < α, ∃ η ∈ E α, ξ ≤ η)
    (hEcl : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsMultIndecLim α →
      ∀ β < α, IsLimitPoint (E α) β → β ∈ E α)
    (hEotp : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsMultIndecLim α →
      Ordinal.type (· < · : E α → E α → Prop) < Ordinal.lift.{u + 1} α)
    (hEcoh : ∀ α, κ.ord < α → α < (Order.succ κ).ord → IsMultIndecLim α →
      ∃ τ < α, ∀ β < α, max κ.ord τ < β → IsLimitPoint (E α) β →
        E β = E α ∩ Set.Iio β) :
    HasSquare κ := by
  classical
  let E1 : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    {η : Ordinal.{u} | ∃ ζ : Ordinal.{u}, 0 < ζ ∧ ζ < cTail α ∧ IsSuccLimit ζ ∧
      η = cHead α + ζ}
  let E2succ : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    let γ₀ := sSup (Set.Iio (Ordinal.log Ordinal.omega0 α))
    Set.range fun n : ℕ ↦ Ordinal.omega0 ^ γ₀ * ((n + 1 : ℕ) : Ordinal.{u})
  let E2lim : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    let γ := Ordinal.log Ordinal.omega0 α
    {η : Ordinal.{u} | ∃ ι : Ordinal.{u}, 0 < ι ∧ ι < cTail γ ∧
      η = Ordinal.omega0 ^ (cHead γ + ι)}
  let E3 : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    let γ₀ := sSup (Set.Iio (Ordinal.log Ordinal.omega0 (Ordinal.log Ordinal.omega0 α)))
    Set.range fun n : ℕ ↦
      Ordinal.omega0 ^ (Ordinal.omega0 ^ γ₀ * ((n + 1 : ℕ) : Ordinal.{u}))
  let F : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    if ¬ Ordinal.IsPrincipal (· + ·) α then E1 α
    else if ¬ IsMultIndec α then
      if IsSuccLimit (Ordinal.log Ordinal.omega0 α) then E2lim α else E2succ α
    else if ¬ IsMultIndecLim α then E3 α
    else E α
  have hF_E1 : ∀ {α}, ¬ Ordinal.IsPrincipal (· + ·) α → F α = E1 α := fun h ↦ by
    simp only [F, h, not_false_eq_true, ↓reduceIte]
  have hF_E2l : ∀ {α}, Ordinal.IsPrincipal (· + ·) α → ¬ IsMultIndec α →
      IsSuccLimit (Ordinal.log Ordinal.omega0 α) → F α = E2lim α := fun h1 h2 h3 ↦ by
    simp only [F, not_not.mpr h1, ↓reduceIte, h2, not_false_eq_true, h3]
  have hF_E2s : ∀ {α}, Ordinal.IsPrincipal (· + ·) α → ¬ IsMultIndec α →
      ¬ IsSuccLimit (Ordinal.log Ordinal.omega0 α) → F α = E2succ α := fun h1 h2 h3 ↦ by
    simp only [F, not_not.mpr h1, ↓reduceIte, h2, not_false_eq_true, h3]
  have hF_E3 : ∀ {α}, IsMultIndec α → ¬ IsMultIndecLim α → F α = E3 α :=
    fun h1 h2 ↦ by
      simp only [F, h1.isPrincipal_add, not_true_eq_false, ↓reduceIte, h1, h2, not_false_eq_true]
  have hF_E : ∀ {α}, IsMultIndecLim α → F α = E α := fun h ↦ by
    simp only [F, h.1.isPrincipal_add, not_true_eq_false, ↓reduceIte, h.1, h]
  have hsSup_Iio_succ :
      ∀ γ₀ : Ordinal.{u}, sSup (Set.Iio (Order.succ γ₀)) = γ₀ := fun γ₀ ↦
    le_antisymm
      (csSup_le' fun x hx ↦ Order.le_of_lt_succ hx)
      (le_csSup Ordinal.bddAbove_of_small (Order.lt_succ γ₀))
  have hω2_le : ∀ {α : Ordinal.{u}},
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      Ordinal.omega0 ^ (2 : Ordinal.{u}) ≤ α := by
    rintro α ⟨δ, hδLim, rfl⟩
    have hωδ : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hδLim
    calc Ordinal.omega0 ^ (2 : Ordinal.{u})
      _ = Ordinal.omega0 * Ordinal.omega0 := by
          rw [← one_add_one_eq_two, Ordinal.opow_add_one, Ordinal.opow_one]
      _ ≤ Ordinal.omega0 * δ := by gcongr
  have hα_pos : ∀ {α : Ordinal.{u}},
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) → 0 < α := fun hLL ↦
    (Ordinal.opow_pos (2 : Ordinal.{u}) Ordinal.omega0_pos).trans_le (hω2_le hLL)
  have hω_lt_LL : ∀ {α : Ordinal.{u}},
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      Ordinal.omega0 < α := fun hLL ↦
    by
      have h1 : Ordinal.omega0 < Ordinal.omega0 ^ (2 : Ordinal.{u}) := by
        simpa using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
          (show (1 : Ordinal.{u}) < 2 by norm_num)
      exact h1.trans_le (hω2_le hLL)
  have hlog_ge2 : ∀ {α : Ordinal.{u}},
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      (2 : Ordinal.{u}) ≤ Ordinal.log Ordinal.omega0 α := fun hLL ↦
    Ordinal.le_log_of_opow_le Ordinal.one_lt_omega0 (hω2_le hLL)
  -- Regime 1 (`¬ IsPrincipal (· + ·) α`):
  have hE1_all : ∀ {α : Ordinal.{u}},
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      ¬ Ordinal.IsPrincipal (· + ·) α →
      E1 α ⊆ Set.Iio α ∧ (∀ η ∈ E1 α, IsSuccLimit η) ∧
      (∀ ξ < α, ∃ η ∈ E1 α, ξ ≤ η) ∧
      (∀ β < α, IsLimitPoint (E1 α) β →
        β ∈ E1 α ∧ ¬ Ordinal.IsPrincipal (· + ·) β ∧
        E1 β = E1 α ∩ Set.Iio β) ∧
      Ordinal.type (· < · : E1 α → E1 α → Prop) < Ordinal.lift.{u + 1} α := by
    intro α hLL hNA
    obtain ⟨hSum, hTpos, hTlt, hRefl⟩ := cHead_add_cTail (hα_pos hLL) hNA
    have hTailAdd : ∀ ζ < cTail α, ζ + Ordinal.omega0 < cTail α := fun ζ hζ ↦ by
      have h1 : cHead α + ζ < α := ((add_lt_add_iff_left (cHead α)).mpr hζ).trans_eq hSum
      have h2 : cHead α + (ζ + Ordinal.omega0) < cHead α + cTail α := by
        rw [← add_assoc, hSum]; exact add_lt_of_exists_limit_omega0_mul hLL h1
      exact (add_lt_add_iff_left (cHead α)).mp h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro η ⟨ζ, _, hζT, _, rfl⟩
      exact ((add_lt_add_iff_left (cHead α)).mpr hζT).trans_eq hSum
    · rintro η ⟨ζ, _, _, hζLim, rfl⟩
      exact Ordinal.isSuccLimit_add (cHead α) hζLim
    · intro ξ hξ
      by_cases hle : ξ < cHead α
      · refine ⟨cHead α + Ordinal.omega0, ⟨Ordinal.omega0, Ordinal.omega0_pos, ?_,
          Ordinal.isSuccLimit_omega0, rfl⟩, hle.le.trans le_self_add⟩
        simpa using hTailAdd 0 hTpos
      · have hge : cHead α ≤ ξ := not_lt.mp hle
        let ζ := ξ - cHead α
        have hζEq : cHead α + ζ = ξ := Ordinal.add_sub_cancel_of_le hge
        have hζT : ζ < cTail α := by
          have h1 : cHead α + ζ < cHead α + cTail α := by rw [hζEq, hSum]; exact hξ
          exact (add_lt_add_iff_left _).mp h1
        have hζ' : ζ + Ordinal.omega0 < cTail α := hTailAdd ζ hζT
        refine ⟨cHead α + (ζ + Ordinal.omega0), ⟨ζ + Ordinal.omega0,
          lt_of_lt_of_le Ordinal.omega0_pos le_add_self,
          hζ', Ordinal.isSuccLimit_add ζ Ordinal.isSuccLimit_omega0, rfl⟩, ?_⟩
        rw [← add_assoc, hζEq]
        exact le_self_add
    · intro β hβα hLim
      have hge : cHead α < β := by
        obtain ⟨y, ⟨ζ, hζ0, _, _, rfl⟩, _, hyβ⟩ := hLim.2 0 hLim.1
        exact (lt_add_of_pos_right (cHead α) hζ0).trans hyβ
      let ζ := β - cHead α
      have hζEq : cHead α + ζ = β := Ordinal.add_sub_cancel_of_le hge.le
      have hζ0 : 0 < ζ := by
        by_contra h0; have h0' : ζ = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [h0', add_zero] at hζEq; exact hge.ne hζEq
      have hζT : ζ < cTail α := by
        have h1 : cHead α + ζ < cHead α + cTail α := by rw [hζEq, hSum]; exact hβα
        exact (add_lt_add_iff_left _).mp h1
      have hζLim : IsSuccLimit ζ :=
        isSuccLimit_of_pos_succ_lt hζ0 fun δ hδ ↦ by
          have h1 : cHead α + δ < β := hζEq ▸ (add_lt_add_iff_left (cHead α)).mpr hδ
          obtain ⟨y, ⟨ζ', _, _, hζ'Lim, rfl⟩, h1', h2'⟩ := hLim.2 (cHead α + δ) h1
          have hδ' : δ < ζ' := (add_lt_add_iff_left _).mp h1'
          have hζ'ζ : ζ' < ζ := (add_lt_add_iff_left _).mp (hζEq ▸ h2')
          exact (hζ'Lim.succ_lt hδ').trans hζ'ζ
      obtain ⟨hNAβ, hHeadβ, hTailβ⟩ := hRefl ζ hζ0 hζT
      rw [hζEq] at hNAβ hHeadβ hTailβ
      refine ⟨⟨ζ, hζ0, hζT, hζLim, hζEq.symm⟩, hNAβ, ?_⟩
      ext η
      simp only [E1, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio, hHeadβ, hTailβ]
      constructor
      · rintro ⟨ι, hι0, hιζ, hιLim, rfl⟩
        exact ⟨⟨ι, hι0, hιζ.trans hζT, hιLim, rfl⟩,
          hζEq ▸ (add_lt_add_iff_left (cHead α)).mpr hιζ⟩
      · rintro ⟨⟨ι, hι0, _, hιLim, rfl⟩, hlt⟩
        rw [← hζEq] at hlt
        exact ⟨ι, hι0, (add_lt_add_iff_left _).mp hlt, hιLim, rfl⟩
    · have hSub : E1 α ⊆ (fun ζ ↦ cHead α + ζ) '' Set.Iio (cTail α) := by
        rintro η ⟨ζ, _, hζT, _, rfl⟩; exact ⟨ζ, hζT, rfl⟩
      have hle := type_subset_image_strictMono hSub fun _ _ _ _ hxy ↦
        (add_lt_add_iff_left _).mpr hxy
      exact hle.trans_lt (Ordinal.lift_lt.mpr hTlt)
  -- Regime 2 (successor exponent):
  have hE2s_all : ∀ {α : Ordinal.{u}},
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      Ordinal.IsPrincipal (· + ·) α → ¬ IsSuccLimit (Ordinal.log Ordinal.omega0 α) →
      E2succ α ⊆ Set.Iio α ∧ (∀ η ∈ E2succ α, IsSuccLimit η) ∧
      (∀ ξ < α, ∃ η ∈ E2succ α, ξ ≤ η) ∧
      (∀ β < α, ¬ IsLimitPoint (E2succ α) β) ∧
      Ordinal.type (· < · : E2succ α → E2succ α → Prop) < Ordinal.lift.{u + 1} α := by
    intro α hLL hPA hNLim
    have hγ2 : (2 : Ordinal.{u}) ≤ Ordinal.log Ordinal.omega0 α := hlog_ge2 hLL
    set γ := Ordinal.log Ordinal.omega0 α
    have hαEq : Ordinal.omega0 ^ γ = α := by
      rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hPA with h0 | ⟨θ, hθ⟩
      · exact False.elim ((hα_pos hLL).ne' h0)
      · dsimp only at hθ; subst hθ
        rw [show γ = θ from Ordinal.log_opow Ordinal.one_lt_omega0 θ]
    have hγPos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ2
    have hSucc : ∃ γ₀, γ = Order.succ γ₀ := by
      by_contra hNo
      apply hNLim
      refine isSuccLimit_of_pos_succ_lt hγPos fun δ hδ ↦ ?_
      rcases (Order.succ_le_of_lt hδ).eq_or_lt with hEq | hlt
      · exact False.elim (hNo ⟨δ, hEq.symm⟩)
      · exact hlt
    obtain ⟨γ₀, hγEq⟩ := hSucc
    have hγ0_eq : sSup (Set.Iio γ) = γ₀ := by rw [hγEq]; exact hsSup_Iio_succ γ₀
    have hγ0_pos : 0 < γ₀ := by
      by_contra h0
      have h0' : γ₀ = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [h0', Order.succ_eq_add_one, zero_add] at hγEq
      have h1 : (2 : Ordinal.{u}) ≤ 1 := hγEq ▸ hγ2
      exact (show (1 : Ordinal.{u}) < 2 by norm_num).not_ge h1
    let f : ℕ → Ordinal.{u} := fun n ↦ Ordinal.omega0 ^ γ₀ * ((n + 1 : ℕ) : Ordinal.{u})
    have hEqRange : E2succ α = Set.range f := by simp [E2succ, γ, hγ0_eq, f]
    have hfMono : StrictMono f := fun m n hmn ↦
      mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right hmn 1)
        (Ordinal.opow_pos γ₀ Ordinal.omega0_pos)
    have hαMul : α = Ordinal.omega0 ^ γ₀ * Ordinal.omega0 := by
      rw [← hαEq, hγEq, Order.succ_eq_add_one, Ordinal.opow_add_one]
    have hUnb : ∀ ξ < α, ∃ n : ℕ, ξ ≤ f n := fun ξ hξ ↦ by
      rw [hαMul] at hξ
      have hq : ξ / (Ordinal.omega0 ^ γ₀) < Ordinal.omega0 :=
        (Ordinal.lt_mul_iff_div_lt (Ordinal.opow_pos γ₀ Ordinal.omega0_pos).ne').mp hξ
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq
      refine ⟨n, ?_⟩
      have h1 : ξ < Ordinal.omega0 ^ γ₀ * ((n : Ordinal.{u}) + 1) := by
        rw [mul_add_one, ← hn]
        nth_rw 1 [← Ordinal.div_add_mod ξ (Ordinal.omega0 ^ γ₀)]
        exact (add_lt_add_iff_left _).mpr
          (Ordinal.mod_lt ξ (Ordinal.opow_pos γ₀ Ordinal.omega0_pos).ne')
      simpa [f, Nat.cast_add, Nat.cast_one] using h1.le
    rw [hEqRange]
    refine ⟨?_, ?_, ?_, fun β hβα ↦ not_isLimitPoint_range_strictMono_nat hfMono hUnb hβα,
      (type_omega0_seq hfMono).trans_lt (Ordinal.lift_lt.mpr (hω_lt_LL hLL))⟩
    · rintro _ ⟨n, rfl⟩
      rw [Set.mem_Iio, hαMul]
      exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (n + 1))
        (Ordinal.opow_pos γ₀ Ordinal.omega0_pos)
    · rintro _ ⟨n, rfl⟩
      have hLimBase : IsSuccLimit (Ordinal.omega0 ^ γ₀) :=
        Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hγ0_pos.ne'
      exact Ordinal.isSuccLimit_mul_left hLimBase (by exact_mod_cast Nat.succ_pos n)
    · intro ξ hξ; obtain ⟨n, hn⟩ := hUnb ξ hξ; exact ⟨f n, ⟨n, rfl⟩, hn⟩
  -- Regime 2 (limit exponent, `¬ IsMultIndec α`):
  have hE2l_all : ∀ {α : Ordinal.{u}},
      (∃ δ : Ordinal.{u}, IsSuccLimit δ ∧ α = Ordinal.omega0 * δ) →
      Ordinal.IsPrincipal (· + ·) α → ¬ IsMultIndec α →
      IsSuccLimit (Ordinal.log Ordinal.omega0 α) →
      E2lim α ⊆ Set.Iio α ∧ (∀ η ∈ E2lim α, IsSuccLimit η) ∧
      (∀ ξ < α, ∃ η ∈ E2lim α, ξ ≤ η) ∧
      (∀ β < α, IsLimitPoint (E2lim α) β →
        β ∈ E2lim α ∧ Ordinal.IsPrincipal (· + ·) β ∧
        ¬ IsMultIndec β ∧ IsSuccLimit (Ordinal.log Ordinal.omega0 β) ∧
        E2lim β = E2lim α ∩ Set.Iio β) ∧
      Ordinal.type (· < · : E2lim α → E2lim α → Prop) < Ordinal.lift.{u + 1} α := by
    intro α hLL hPA hNM hγLim
    set γ := Ordinal.log Ordinal.omega0 α
    have hαEq : Ordinal.omega0 ^ γ = α := by
      rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hPA with h0 | ⟨θ, hθ⟩
      · exact False.elim ((hα_pos hLL).ne' h0)
      · dsimp only at hθ; subst hθ
        rw [show γ = θ from Ordinal.log_opow Ordinal.one_lt_omega0 θ]
    have hγNA : ¬ Ordinal.IsPrincipal (· + ·) γ := by
      intro hPγ
      rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hPγ with h0 | ⟨θ, hθ⟩
      · exact hγLim.ne_bot h0
      · dsimp only at hθ
        apply hNM
        refine isMultIndec_iff_exists_opow_opow.mpr ⟨θ, ?_, by rw [← hαEq, ← hθ]⟩
        by_contra h0
        have hθ0 : θ = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [hθ0, Ordinal.opow_zero] at hθ
        have h2 : (2 : Ordinal.{u}) ≤ 1 := hθ.symm ▸ hlog_ge2 hLL
        exact (show (1 : Ordinal.{u}) < 2 by norm_num).not_ge h2
    obtain ⟨hSum, hTpos, hTlt, hRefl⟩ := cHead_add_cTail hγLim.bot_lt hγNA
    have hTailLim : IsSuccLimit (cTail γ) :=
      isSuccLimit_of_pos_succ_lt hTpos fun δ hδ ↦ by
        have h1 : cHead γ + δ < γ := ((add_lt_add_iff_left (cHead γ)).mpr hδ).trans_eq hSum
        have h2 : cHead γ + (δ + 1) < cHead γ + cTail γ := by
          rw [← add_assoc, hSum]; simpa [Order.succ_eq_add_one] using hγLim.succ_lt h1
        simpa [Order.succ_eq_add_one] using (add_lt_add_iff_left (cHead γ)).mp h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro η ⟨ι, _, hιT, rfl⟩
      have h1 : cHead γ + ι < γ := ((add_lt_add_iff_left (cHead γ)).mpr hιT).trans_eq hSum
      exact ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr h1).trans_eq hαEq
    · rintro η ⟨ι, hι0, _, rfl⟩
      exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
        (lt_of_lt_of_le hι0 le_add_self).ne'
    · intro ξ hξ
      have hLimα : IsSuccLimit α := by
        rw [← hαEq]
        exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hγLim.bot_lt.ne'
      have hlogξ : Ordinal.log Ordinal.omega0 (ξ + 1) < γ := by
        rw [← Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0
          (by rw [← Order.succ_eq_add_one]; exact (Order.bot_lt_succ ξ).ne'), hαEq]
        rw [← Order.succ_eq_add_one]; exact hLimα.succ_lt hξ
      let θ := Ordinal.log Ordinal.omega0 (ξ + 1) + 1
      have hθγ : θ < γ := by
        change Ordinal.log Ordinal.omega0 (ξ + 1) + 1 < γ
        rw [← Order.succ_eq_add_one]; exact hγLim.succ_lt hlogξ
      have hξle : ξ ≤ Ordinal.omega0 ^ θ := by
        have h1 : ξ + 1 < Ordinal.omega0 ^ θ := by
          change ξ + 1 < Ordinal.omega0 ^ (Ordinal.log Ordinal.omega0 (ξ + 1) + 1)
          rw [← Order.succ_eq_add_one]
          exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 (ξ + 1)
        exact ((Order.lt_succ ξ).trans (by simpa [Order.succ_eq_add_one] using h1)).le
      by_cases hle : θ < cHead γ
      · refine ⟨Ordinal.omega0 ^ (cHead γ + 1),
          ⟨1, zero_lt_one, by
            have h01 : (0 : Ordinal.{u}) + 1 < cTail γ := by
              rw [← Order.succ_eq_add_one]; exact hTailLim.succ_lt hTpos
            simpa using h01, rfl⟩, ?_⟩
        exact hξle.trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos (hle.le.trans le_self_add))
      · have hge : cHead γ ≤ θ := not_lt.mp hle
        let ι := θ - cHead γ
        have hιEq : cHead γ + ι = θ := Ordinal.add_sub_cancel_of_le hge
        have hιT : ι < cTail γ := by
          have h1 : cHead γ + ι < cHead γ + cTail γ := by rw [hιEq, hSum]; exact hθγ
          exact (add_lt_add_iff_left _).mp h1
        refine ⟨Ordinal.omega0 ^ (cHead γ + (ι + 1)),
          ⟨ι + 1, by rw [← Order.succ_eq_add_one]; exact Order.bot_lt_succ ι,
            by rw [← Order.succ_eq_add_one]; exact hTailLim.succ_lt hιT, rfl⟩, ?_⟩
        exact hξle.trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos
          (by rw [← hιEq]; exact add_le_add_right le_self_add _))
    · intro β hβα hLim
      have hβ_gt : Ordinal.omega0 ^ (cHead γ) < β := by
        obtain ⟨y, ⟨ι, hι0, _, rfl⟩, _, hyβ⟩ := hLim.2 0 hLim.1
        exact ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
          (lt_add_of_pos_right _ hι0)).trans hyβ
      have hβ_pos : 0 < β := (Ordinal.opow_pos _ Ordinal.omega0_pos).trans hβ_gt
      let γβ := Ordinal.log Ordinal.omega0 β
      have hγβ_gt : cHead γ < γβ := by
        obtain ⟨y, ⟨ι, hι0, _, rfl⟩, _, hyβ⟩ := hLim.2 0 hLim.1
        have h1 : cHead γ + ι ≤ γβ := Ordinal.le_log_of_opow_le Ordinal.one_lt_omega0 hyβ.le
        exact (lt_add_of_pos_right _ hι0).trans_le h1
      have hγβ_lt : γβ < γ := by
        rw [← Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 hβ_pos.ne', hαEq]; exact hβα
      have hβEq : Ordinal.omega0 ^ γβ = β := by
        apply le_antisymm (Ordinal.opow_log_le_self Ordinal.omega0 hβ_pos.ne')
        by_contra hlt
        have hlt' : Ordinal.omega0 ^ γβ < β := not_le.mp hlt
        obtain ⟨y, ⟨ι, _, _, rfl⟩, hy1, hy2⟩ := hLim.2 (Ordinal.omega0 ^ γβ) hlt'
        have h1 : γβ < cHead γ + ι :=
          (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hy1
        have h2 : cHead γ + ι ≤ γβ := Ordinal.le_log_of_opow_le Ordinal.one_lt_omega0 hy2.le
        exact h1.not_ge h2
      let ι := γβ - cHead γ
      have hιEq : cHead γ + ι = γβ := Ordinal.add_sub_cancel_of_le hγβ_gt.le
      have hι0 : 0 < ι := by
        by_contra h0; have h0' : ι = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [h0', add_zero] at hιEq; exact hγβ_gt.ne hιEq
      have hιT : ι < cTail γ := by
        have h1 : cHead γ + ι < cHead γ + cTail γ := by rw [hιEq, hSum]; exact hγβ_lt
        exact (add_lt_add_iff_left _).mp h1
      have hγβLim : IsSuccLimit γβ :=
        isSuccLimit_of_pos_succ_lt (zero_le.trans_lt hγβ_gt) fun δ hδ ↦ by
          have h1 : Ordinal.omega0 ^ δ < β := by
            rw [← hβEq]; exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hδ
          obtain ⟨y, ⟨ι', _, _, rfl⟩, hy1, hy2⟩ := hLim.2 _ h1
          have hδ' : δ < cHead γ + ι' :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hy1
          obtain ⟨z, ⟨ι'', _, _, rfl⟩, hz1, hz2⟩ := hLim.2 _ hy2
          have hA : cHead γ + ι' < cHead γ + ι'' :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hz1
          have hB : cHead γ + ι'' < γβ :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp (hβEq.symm ▸ hz2)
          exact (Order.succ_le_of_lt hδ').trans_lt (hA.trans hB)
      obtain ⟨hNAγβ, hHeadγβ, hTailγβ⟩ := hRefl ι hι0 hιT
      rw [hιEq] at hNAγβ hHeadγβ hTailγβ
      have hPAβ : Ordinal.IsPrincipal (· + ·) β :=
        hβEq ▸ Ordinal.isPrincipal_add_omega0_opow γβ
      have hNMβ : ¬ IsMultIndec β := by
        intro hMβ
        obtain ⟨θ, _, hθ⟩ := isMultIndec_iff_exists_opow_opow.mp hMβ
        have h1 : γβ = Ordinal.omega0 ^ θ := by
          rw [← hβEq] at hθ
          exact (Ordinal.opow_right_inj Ordinal.one_lt_omega0).mp hθ
        exact hNAγβ (h1 ▸ Ordinal.isPrincipal_add_omega0_opow θ)
      refine ⟨⟨ι, hι0, hιT, by rw [hιEq, hβEq]⟩, hPAβ, hNMβ, hγβLim, ?_⟩
      ext η
      simp only [E2lim, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio,
        show Ordinal.log Ordinal.omega0 β = γβ from rfl, hHeadγβ, hTailγβ]
      constructor
      · rintro ⟨ζ, hζ0, hζι, rfl⟩
        exact ⟨⟨ζ, hζ0, hζι.trans hιT, rfl⟩,
          by rw [← hβEq, ← hιEq]
             exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
               ((add_lt_add_iff_left _).mpr hζι)⟩
      · rintro ⟨⟨ζ, hζ0, _, rfl⟩, hlt⟩
        rw [← hβEq, ← hιEq] at hlt
        have h1 := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hlt
        exact ⟨ζ, hζ0, (add_lt_add_iff_left _).mp h1, rfl⟩
    · have hSub :
          E2lim α ⊆ (fun ι ↦ Ordinal.omega0 ^ (cHead γ + ι)) '' Set.Iio (cTail γ) := by
        rintro η ⟨ι, _, hιT, rfl⟩; exact ⟨ι, hιT, rfl⟩
      have hle := type_subset_image_strictMono hSub fun _ _ _ _ hxy ↦
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr ((add_lt_add_iff_left _).mpr hxy)
      have hTltα : cTail γ < α := by
        calc cTail γ < γ := hTlt
          _ ≤ Ordinal.omega0 ^ γ := Ordinal.right_le_opow γ Ordinal.one_lt_omega0
          _ = α := hαEq
      exact hle.trans_lt (Ordinal.lift_lt.mpr hTltα)
  -- Regime 3 (`IsMultIndec α ∧ ¬ IsMultIndecLim α`):
  have hE3_all : ∀ {α : Ordinal.{u}},
      IsMultIndec α → ¬ IsMultIndecLim α →
      E3 α ⊆ Set.Iio α ∧ (∀ η ∈ E3 α, IsSuccLimit η) ∧
      (∀ ξ < α, ∃ η ∈ E3 α, ξ ≤ η) ∧
      (∀ β < α, ¬ IsLimitPoint (E3 α) β) ∧
      Ordinal.type (· < · : E3 α → E3 α → Prop) < Ordinal.lift.{u + 1} α := by
    intro α hM hNML
    obtain ⟨γ, hγPos, hαEq⟩ := isMultIndec_iff_exists_opow_opow.mp hM
    have hlog1 : Ordinal.log Ordinal.omega0 α = Ordinal.omega0 ^ γ := by
      rw [hαEq, Ordinal.log_opow Ordinal.one_lt_omega0]
    have hlog2 : Ordinal.log Ordinal.omega0 (Ordinal.log Ordinal.omega0 α) = γ := by
      rw [hlog1, Ordinal.log_opow Ordinal.one_lt_omega0]
    have hγNLim : ¬ IsSuccLimit γ := fun hLim ↦
      hNML (isMultIndecLim_iff_exists_opow_opow.mpr ⟨γ, hLim, hαEq⟩)
    have hSucc : ∃ γ₀, γ = Order.succ γ₀ := by
      by_contra hNo
      apply hγNLim
      refine isSuccLimit_of_pos_succ_lt hγPos fun δ hδ ↦ ?_
      rcases (Order.succ_le_of_lt hδ).eq_or_lt with hEq | hlt
      · exact False.elim (hNo ⟨δ, hEq.symm⟩)
      · exact hlt
    obtain ⟨γ₀, hγEq⟩ := hSucc
    have hγ0_eq : sSup (Set.Iio γ) = γ₀ := by rw [hγEq]; exact hsSup_Iio_succ γ₀
    let f : ℕ → Ordinal.{u} := fun n ↦
      Ordinal.omega0 ^ (Ordinal.omega0 ^ γ₀ * ((n + 1 : ℕ) : Ordinal.{u}))
    have hEqRange : E3 α = Set.range f := by simp [E3, hlog2, hγ0_eq, f]
    have hfMono : StrictMono f := fun m n hmn ↦
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_right hmn 1)
          (Ordinal.opow_pos γ₀ Ordinal.omega0_pos))
    have hαMul : Ordinal.omega0 ^ γ = Ordinal.omega0 ^ γ₀ * Ordinal.omega0 := by
      rw [hγEq, Order.succ_eq_add_one, Ordinal.opow_add_one]
    have hUnb : ∀ ξ < α, ∃ n : ℕ, ξ ≤ f n := fun ξ hξ ↦ by
      have h1 : Ordinal.log Ordinal.omega0 (ξ + 1) < Ordinal.omega0 ^ γ := by
        rw [← Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0
          (by rw [← Order.succ_eq_add_one]; exact (Order.bot_lt_succ ξ).ne'), ← hαEq]
        rw [← Order.succ_eq_add_one]; exact hM.isSuccLimit.succ_lt hξ
      rw [hαMul] at h1
      have hq : Ordinal.log Ordinal.omega0 (ξ + 1) / (Ordinal.omega0 ^ γ₀) < Ordinal.omega0 :=
        (Ordinal.lt_mul_iff_div_lt (Ordinal.opow_pos γ₀ Ordinal.omega0_pos).ne').mp h1
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq
      refine ⟨n + 1, ?_⟩
      have h2 : Ordinal.log Ordinal.omega0 (ξ + 1) <
          Ordinal.omega0 ^ γ₀ * ((n : Ordinal.{u}) + 1) := by
        rw [mul_add_one, ← hn]
        nth_rw 1 [← Ordinal.div_add_mod
          (Ordinal.log Ordinal.omega0 (ξ + 1)) (Ordinal.omega0 ^ γ₀)]
        exact (add_lt_add_iff_left _).mpr
          (Ordinal.mod_lt _ (Ordinal.opow_pos γ₀ Ordinal.omega0_pos).ne')
      have h3 : Ordinal.log Ordinal.omega0 (ξ + 1) + 1 ≤
          Ordinal.omega0 ^ γ₀ * (((n + 1) + 1 : ℕ) : Ordinal.{u}) := by
        have hstep : Ordinal.omega0 ^ γ₀ * ((n : Ordinal.{u}) + 1) + 1 ≤
            Ordinal.omega0 ^ γ₀ * (((n + 1) + 1 : ℕ) : Ordinal.{u}) := by
          have hpos : (1 : Ordinal.{u}) ≤ Ordinal.omega0 ^ γ₀ :=
            Order.one_le_iff_pos.mpr (Ordinal.opow_pos γ₀ Ordinal.omega0_pos)
          have hmul : Ordinal.omega0 ^ γ₀ * ((n : Ordinal.{u}) + 1) + Ordinal.omega0 ^ γ₀ =
              Ordinal.omega0 ^ γ₀ * (((n + 1) + 1 : ℕ) : Ordinal.{u}) := by
            rw [← mul_add_one]; push_cast; rfl
          exact (add_le_add_right hpos _).trans_eq hmul
        have hsucc : Order.succ (Ordinal.log Ordinal.omega0 (ξ + 1)) ≤
            Ordinal.omega0 ^ γ₀ * ((n : Ordinal.{u}) + 1) := Order.succ_le_of_lt h2
        rw [Order.succ_eq_add_one] at hsucc
        exact hsucc.trans (le_self_add.trans hstep)
      have h4 : ξ + 1 < Ordinal.omega0 ^ (Ordinal.log Ordinal.omega0 (ξ + 1) + 1) := by
        rw [← Order.succ_eq_add_one]
        exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 (ξ + 1)
      have hξlt : ξ < ξ + 1 := by rw [← Order.succ_eq_add_one]; exact Order.lt_succ ξ
      exact (hξlt.trans h4).le.trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos h3)
    rw [hEqRange]
    refine ⟨?_, ?_, ?_, fun β hβα ↦ not_isLimitPoint_range_strictMono_nat hfMono hUnb hβα,
      (type_omega0_seq hfMono).trans_lt (Ordinal.lift_lt.mpr hM.1)⟩
    · rintro _ ⟨n, rfl⟩
      rw [Set.mem_Iio, hαEq, hαMul]
      exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        (mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (n + 1))
          (Ordinal.opow_pos γ₀ Ordinal.omega0_pos))
    · rintro _ ⟨n, rfl⟩
      exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
        (mul_pos (Ordinal.opow_pos γ₀ Ordinal.omega0_pos)
          (by exact_mod_cast Nat.succ_pos n)).ne'
    · intro ξ hξ; obtain ⟨n, hn⟩ := hUnb ξ hξ; exact ⟨f n, ⟨n, rfl⟩, hn⟩
  -- Assemble `hasSquare_of_eventually_coherent`:
  refine hasSquare_of_eventually_coherent hκ F ?_ ?_ ?_ ?_ ?_ ?_
  · intro α h1 h2 hLL
    by_cases hPA : Ordinal.IsPrincipal (· + ·) α
    · by_cases hM : IsMultIndec α
      · by_cases hML : IsMultIndecLim α
        · rw [hF_E hML]; exact hEsub α h1 h2 hML
        · rw [hF_E3 hM hML]; exact (hE3_all hM hML).1
      · by_cases hLim : IsSuccLimit (Ordinal.log Ordinal.omega0 α)
        · rw [hF_E2l hPA hM hLim]; exact (hE2l_all hLL hPA hM hLim).1
        · rw [hF_E2s hPA hM hLim]; exact (hE2s_all hLL hPA hLim).1
    · rw [hF_E1 hPA]; exact (hE1_all hLL hPA).1
  · intro α h1 h2 hLL
    by_cases hPA : Ordinal.IsPrincipal (· + ·) α
    · by_cases hM : IsMultIndec α
      · by_cases hML : IsMultIndecLim α
        · rw [hF_E hML]; exact fun η hη ↦ (hEind α h1 h2 hML η hη).isSuccLimit
        · rw [hF_E3 hM hML]; exact (hE3_all hM hML).2.1
      · by_cases hLim : IsSuccLimit (Ordinal.log Ordinal.omega0 α)
        · rw [hF_E2l hPA hM hLim]; exact (hE2l_all hLL hPA hM hLim).2.1
        · rw [hF_E2s hPA hM hLim]; exact (hE2s_all hLL hPA hLim).2.1
    · rw [hF_E1 hPA]; exact (hE1_all hLL hPA).2.1
  · intro α h1 h2 hLL
    by_cases hPA : Ordinal.IsPrincipal (· + ·) α
    · by_cases hM : IsMultIndec α
      · by_cases hML : IsMultIndecLim α
        · rw [hF_E hML]; exact hEunb α h1 h2 hML
        · rw [hF_E3 hM hML]; exact (hE3_all hM hML).2.2.1
      · by_cases hLim : IsSuccLimit (Ordinal.log Ordinal.omega0 α)
        · rw [hF_E2l hPA hM hLim]; exact (hE2l_all hLL hPA hM hLim).2.2.1
        · rw [hF_E2s hPA hM hLim]; exact (hE2s_all hLL hPA hLim).2.2.1
    · rw [hF_E1 hPA]; exact (hE1_all hLL hPA).2.2.1
  · intro α h1 h2 hLL β hβα hLimβ
    by_cases hPA : Ordinal.IsPrincipal (· + ·) α
    · by_cases hM : IsMultIndec α
      · by_cases hML : IsMultIndecLim α
        · rw [hF_E hML] at hLimβ ⊢; exact hEcl α h1 h2 hML β hβα hLimβ
        · rw [hF_E3 hM hML] at hLimβ; exact ((hE3_all hM hML).2.2.2.1 β hβα hLimβ).elim
      · by_cases hLim : IsSuccLimit (Ordinal.log Ordinal.omega0 α)
        · rw [hF_E2l hPA hM hLim] at hLimβ ⊢
          exact ((hE2l_all hLL hPA hM hLim).2.2.2.1 β hβα hLimβ).1
        · rw [hF_E2s hPA hM hLim] at hLimβ
          exact ((hE2s_all hLL hPA hLim).2.2.2.1 β hβα hLimβ).elim
    · rw [hF_E1 hPA] at hLimβ ⊢; exact ((hE1_all hLL hPA).2.2.2.1 β hβα hLimβ).1
  · intro α h1 h2 hLL
    by_cases hPA : Ordinal.IsPrincipal (· + ·) α
    · by_cases hM : IsMultIndec α
      · by_cases hML : IsMultIndecLim α
        · rw [hF_E hML]; exact hEotp α h1 h2 hML
        · rw [hF_E3 hM hML]; exact (hE3_all hM hML).2.2.2.2
      · by_cases hLim : IsSuccLimit (Ordinal.log Ordinal.omega0 α)
        · rw [hF_E2l hPA hM hLim]; exact (hE2l_all hLL hPA hM hLim).2.2.2.2
        · rw [hF_E2s hPA hM hLim]; exact (hE2s_all hLL hPA hLim).2.2.2.2
    · rw [hF_E1 hPA]; exact (hE1_all hLL hPA).2.2.2.2
  · intro α h1 h2 hLL
    by_cases hPA : Ordinal.IsPrincipal (· + ·) α
    · by_cases hM : IsMultIndec α
      · by_cases hML : IsMultIndecLim α
        · obtain ⟨τ, hτα, hτ⟩ := hEcoh α h1 h2 hML
          refine ⟨τ, hτα, fun β hβα hmax hLimβ ↦ ?_⟩
          rw [hF_E hML] at hLimβ ⊢
          have hMLβ : IsMultIndecLim β :=
            isMultIndecLim_of_isLimitPoint (hEind α h1 h2 hML) hLimβ
          rw [hF_E hMLβ]
          exact hτ β hβα hmax hLimβ
        · refine ⟨0, hα_pos hLL, fun β hβα _ hLimβ ↦ ?_⟩
          rw [hF_E3 hM hML] at hLimβ
          exact ((hE3_all hM hML).2.2.2.1 β hβα hLimβ).elim
      · by_cases hLim : IsSuccLimit (Ordinal.log Ordinal.omega0 α)
        · refine ⟨0, hα_pos hLL, fun β hβα _ hLimβ ↦ ?_⟩
          rw [hF_E2l hPA hM hLim] at hLimβ ⊢
          obtain ⟨_, hPAβ, hNMβ, hLimβ', hEq⟩ :=
            (hE2l_all hLL hPA hM hLim).2.2.2.1 β hβα hLimβ
          rw [hF_E2l hPAβ hNMβ hLimβ']
          exact hEq
        · refine ⟨0, hα_pos hLL, fun β hβα _ hLimβ ↦ ?_⟩
          rw [hF_E2s hPA hM hLim] at hLimβ
          exact ((hE2s_all hLL hPA hLim).2.2.2.1 β hβα hLimβ).elim
    · refine ⟨0, hα_pos hLL, fun β hβα _ hLimβ ↦ ?_⟩
      rw [hF_E1 hPA] at hLimβ ⊢
      obtain ⟨_, hNAβ, hEq⟩ := (hE1_all hLL hPA).2.2.2.1 β hβα hLimβ
      rw [hF_E1 hNAβ]
      exact hEq

end Cardinal
