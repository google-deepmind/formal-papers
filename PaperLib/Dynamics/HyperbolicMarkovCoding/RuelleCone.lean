module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# Birkhoff Cone Contraction and Hölder Spectral Gap

Proves the Birkhoff projective cone contraction for the branch transfer operator
`Dynamics.sftBranchTransferOp` on a primitive one-sided Markov shift with a $\rho$-Hölder
potential, and deduces existence of the positive $\rho$-Hölder eigenfunction, leading positive
eigenvalue, and uniform exponential spectral gap in `Dynamics.oneSidedHolderNorm`.

## Main declarations
- `Dynamics.exists_ruelle_eigenfunction_and_spectral_gap`: proved under standard Lean axioms,
  existence of the positive
  leading eigenvalue $\lambda > 0$, positive $\rho$-Hölder eigenfunction $h_{\mathrm{raw}}$,
  and exponential $\rho$-Hölder spectral gap for `sftBranchTransferOp`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Matrix

namespace Dynamics

section BirkhoffCone

variable {ι : Type*}

/-- Closed local log-Hölder cone $\overline{\mathcal{C}}_a$. -/
private def ConeMem (T : ι → ι → Prop) (ρ a : ℝ) (u : OneSidedMarkovSpace T → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x y : OneSidedMarkovSpace T,
      OneSidedAgreesUpTo n x y → u x ≤ Real.exp (a * ρ ^ n) * u y

/-- Strict positive local log-Hölder cone $\mathcal{C}_a$. -/
private def PosConeMem (T : ι → ι → Prop) (ρ a : ℝ) (f : OneSidedMarkovSpace T → ℝ) : Prop :=
  (∀ x, 0 < f x) ∧ ConeMem T ρ a f

/-- Cone partial order $u \preceq_a v$ ($v - u \in \overline{\mathcal{C}}_a$). -/
private def ConeLE (T : ι → ι → Prop) (ρ a : ℝ) (u v : OneSidedMarkovSpace T → ℝ) : Prop :=
  ConeMem T ρ a (v - u)

/-- Projective cone closeness: $\exists \alpha > 0$ with
$\alpha f \preceq_a g \preceq_a e^d \alpha f$. -/
private def ConeClose (T : ι → ι → Prop) (ρ a : ℝ) (f g : OneSidedMarkovSpace T → ℝ)
    (d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ α > 0, ConeLE T ρ a (α • f) g ∧ ConeLE T ρ a g ((Real.exp d * α) • f)

private lemma coneMem_zero (T : ι → ι → Prop) (ρ a : ℝ) : ConeMem T ρ a 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ _ _ ↦ by simp⟩

private lemma coneMem_const (T : ι → ι → Prop) {ρ a c : ℝ} (hρ0 : 0 < ρ) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : ConeMem T ρ a (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, fun n _ _ _ _ ↦ by
    have : 1 ≤ Real.exp (a * ρ ^ n) := Real.one_le_exp (mul_nonneg ha (pow_nonneg hρ0.le n))
    nlinarith⟩

private lemma posConeMem_const (T : ι → ι → Prop) {ρ a c : ℝ} (hρ0 : 0 < ρ) (ha : 0 ≤ a)
    (hc : 0 < c) : PosConeMem T ρ a (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, coneMem_const T hρ0 ha hc.le⟩

private lemma coneMem_add {T : ι → ι → Prop} {ρ a : ℝ} {u v : OneSidedMarkovSpace T → ℝ}
    (hu : ConeMem T ρ a u) (hv : ConeMem T ρ a v) : ConeMem T ρ a (u + v) :=
  ⟨fun x ↦ add_nonneg (hu.1 x) (hv.1 x), fun n hn x y hxy ↦ by
    simp only [Pi.add_apply, mul_add]
    exact add_le_add (hu.2 n hn x y hxy) (hv.2 n hn x y hxy)⟩

private lemma coneMem_smul {T : ι → ι → Prop} {ρ a c : ℝ} {u : OneSidedMarkovSpace T → ℝ}
    (hc : 0 ≤ c) (hu : ConeMem T ρ a u) : ConeMem T ρ a (c • u) :=
  ⟨fun x ↦ mul_nonneg hc (hu.1 x), fun n hn x y hxy ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc c * u x ≤ c * (Real.exp (a * ρ ^ n) * u y) :=
          mul_le_mul_of_nonneg_left (hu.2 n hn x y hxy) hc
      _ = Real.exp (a * ρ ^ n) * (c * u y) := by ring⟩

private lemma posConeMem_smul {T : ι → ι → Prop} {ρ a c : ℝ} {f : OneSidedMarkovSpace T → ℝ}
    (hc : 0 < c) (hf : PosConeMem T ρ a f) : PosConeMem T ρ a (c • f) :=
  ⟨fun x ↦ mul_pos hc (hf.1 x), coneMem_smul hc.le hf.2⟩

private lemma coneMem_mono {T : ι → ι → Prop} {ρ a₁ a₂ : ℝ} (hρ0 : 0 < ρ) (ha : a₁ ≤ a₂)
    {u : OneSidedMarkovSpace T → ℝ} (hu : ConeMem T ρ a₁ u) : ConeMem T ρ a₂ u :=
  ⟨hu.1, fun n hn x y hxy ↦ (hu.2 n hn x y hxy).trans <|
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha
      (pow_nonneg hρ0.le n))) (hu.1 y)⟩

private lemma coneMem_of_tendsto {T : ι → ι → Prop} {ρ a : ℝ}
    {u : ℕ → OneSidedMarkovSpace T → ℝ} {v : OneSidedMarkovSpace T → ℝ}
    (hu : ∀ k, ConeMem T ρ a (u k)) (ht : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x))) :
    ConeMem T ρ a v :=
  ⟨fun x ↦ ge_of_tendsto (ht x) (Eventually.of_forall fun k ↦ (hu k).1 x),
    fun n hn x y hxy ↦ le_of_tendsto_of_tendsto (ht x) ((ht y).const_mul _)
      (Eventually.of_forall fun k ↦ (hu k).2 n hn x y hxy)⟩

private lemma coneLE_pointwise {T : ι → ι → Prop} {ρ a : ℝ} {u v : OneSidedMarkovSpace T → ℝ}
    (h : ConeLE T ρ a u v) (x : OneSidedMarkovSpace T) : u x ≤ v x :=
  sub_nonneg.mp (h.1 x)

private lemma coneLE_refl {T : ι → ι → Prop} {ρ a : ℝ} (u : OneSidedMarkovSpace T → ℝ) :
    ConeLE T ρ a u u := by
  simpa [ConeLE] using coneMem_zero T ρ a

private lemma coneLE_trans {T : ι → ι → Prop} {ρ a : ℝ} {u v w : OneSidedMarkovSpace T → ℝ}
    (huv : ConeLE T ρ a u v) (hvw : ConeLE T ρ a v w) : ConeLE T ρ a u w := by
  have hsum := coneMem_add hvw huv
  rwa [show (w - v) + (v - u) = w - u from funext fun x ↦ by simp] at hsum

private lemma coneLE_antisymm {T : ι → ι → Prop} {ρ a : ℝ} {u v : OneSidedMarkovSpace T → ℝ}
    (huv : ConeLE T ρ a u v) (hvu : ConeLE T ρ a v u) : u = v :=
  funext fun x ↦ le_antisymm (coneLE_pointwise huv x) (coneLE_pointwise hvu x)

private lemma coneLE_smul_of_nonneg {T : ι → ι → Prop} {ρ a c : ℝ}
    {u v : OneSidedMarkovSpace T → ℝ} (hc : 0 ≤ c) (h : ConeLE T ρ a u v) :
    ConeLE T ρ a (c • u) (c • v) := by
  have hs := coneMem_smul hc h
  rwa [show c • (v - u) = c • v - c • u from funext fun x ↦ by simp [mul_sub]] at hs

private lemma coneLE_smul_le_smul {T : ι → ι → Prop} {ρ a c₁ c₂ : ℝ}
    {u : OneSidedMarkovSpace T → ℝ} (hc : c₁ ≤ c₂) (hu : ConeMem T ρ a u) :
    ConeLE T ρ a (c₁ • u) (c₂ • u) := by
  have hs := coneMem_smul (sub_nonneg.mpr hc) hu
  rwa [show (c₂ - c₁) • u = c₂ • u - c₁ • u from funext fun x ↦ by simp [sub_mul]] at hs

private lemma coneClose_mono {T : ι → ι → Prop} {ρ a d₁ d₂ : ℝ} {f g : OneSidedMarkovSpace T → ℝ}
    (hf : ConeMem T ρ a f) (hd : d₁ ≤ d₂) (hc : ConeClose T ρ a f g d₁) :
    ConeClose T ρ a f g d₂ := by
  obtain ⟨hd₁, α, hα, hlo, hhi⟩ := hc
  refine ⟨hd₁.trans hd, α, hα, hlo, coneLE_trans hhi ?_⟩
  exact coneLE_smul_le_smul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) hα.le) hf

private lemma coneClose_smul {T : ι → ι → Prop} {ρ a d c₁ c₂ : ℝ}
    {f g : OneSidedMarkovSpace T → ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc : ConeClose T ρ a f g d) : ConeClose T ρ a (c₁ • f) (c₂ • g) d := by
  obtain ⟨hd, α, hα, hlo, hhi⟩ := hc
  refine ⟨hd, c₂ / c₁ * α, by positivity, ?_, ?_⟩
  · have h1 := coneLE_smul_of_nonneg hc₂.le hlo
    rwa [show c₂ • (α • f) = (c₂ / c₁ * α) • (c₁ • f) from funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc₁.ne']] at h1
  · have h2 := coneLE_smul_of_nonneg hc₂.le hhi
    rwa [show c₂ • ((Real.exp d * α) • f) = (Real.exp d * (c₂ / c₁ * α)) • (c₁ • f) from
      funext fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc₁.ne']] at h2

private lemma coneMem_bddAbove [Finite ι] [Nonempty ι] {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha : 0 ≤ a) {u : OneSidedMarkovSpace T → ℝ} (hu : ConeMem T ρ a u) :
    IsOneSidedHolder ρ u ∧
      oneSidedHolderSeminorm ρ u ≤ max 2 (a * Real.exp (a * ρ)) * oneSidedSupNorm u := by
  classical
  have := Fintype.ofFinite ι
  let z : ι → OneSidedMarkovSpace T := fun b ↦ (exists_oneSided_val_zero hirr b).choose
  have hz : ∀ b, (z b).val 0 = b := fun b ↦ (exists_oneSided_val_zero hirr b).choose_spec
  let M : ℝ := Real.exp (a * ρ) * Finset.univ.sup' Finset.univ_nonempty (fun b : ι ↦ u (z b))
  have hM_bdd : ∀ x, |u x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hu.1 x)]
    have hagr : OneSidedAgreesUpTo 1 x (z (x.val 0)) := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; exact (hz (x.val 0)).symm
    calc u x ≤ Real.exp (a * ρ ^ 1) * u (z (x.val 0)) := hu.2 1 le_rfl x (z (x.val 0)) hagr
      _ ≤ M := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b : ι ↦ u (z b)) (Finset.mem_univ (x.val 0))) (Real.exp_pos _).le
  have hsup_bdd : BddAbove (range fun x ↦ |u x|) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hM_bdd x⟩
  have habs_le : ∀ x, |u x| ≤ oneSidedSupNorm u := fun x ↦ by
    rw [oneSidedSupNorm_def]; exact le_csSup hsup_bdd ⟨x, rfl⟩
  have hux_le : ∀ x, u x ≤ oneSidedSupNorm u := fun x ↦ (le_abs_self (u x)).trans (habs_le x)
  have hH_nn : 0 ≤ max 2 (a * Real.exp (a * ρ)) * oneSidedSupNorm u :=
    mul_nonneg (le_trans zero_le_two (le_max_left _ _)) (oneSidedSupNorm_nonneg u)
  have hH : ∀ n : ℕ, ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo n x y →
      |u x - u y| ≤ max 2 (a * Real.exp (a * ρ)) * oneSidedSupNorm u * ρ ^ n := fun n x y hxy ↦ by
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      have h1 : |u x - u y| ≤ 2 * oneSidedSupNorm u := by
        linarith [abs_sub (u x) (u y), habs_le x, habs_le y]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (oneSidedSupNorm_nonneg u))
    | succ m =>
      have hpow_le : ρ ^ (m + 1) ≤ ρ := by
        simpa [pow_one] using pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.succ_pos m)
      have hexp_bound : Real.exp (a * ρ ^ (m + 1)) - 1 ≤ a * Real.exp (a * ρ) * ρ ^ (m + 1) := by
        have ht : 0 ≤ a * ρ ^ (m + 1) := mul_nonneg ha (pow_nonneg hρ0.le _)
        calc Real.exp (a * ρ ^ (m + 1)) - 1
            ≤ (a * ρ ^ (m + 1)) * Real.exp (a * ρ ^ (m + 1)) := exp_sub_one_le_mul_exp _
          _ ≤ (a * ρ ^ (m + 1)) * Real.exp (a * ρ) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hpow_le ha)) ht
          _ = a * Real.exp (a * ρ) * ρ ^ (m + 1) := by ring
      have hxy' : u x - u y ≤ a * Real.exp (a * ρ) * oneSidedSupNorm u * ρ ^ (m + 1) := by
        have h1 : u x - u y ≤ (Real.exp (a * ρ ^ (m + 1)) - 1) * u y := by
          linarith [hu.2 (m + 1) (Nat.succ_pos m) x y hxy]
        calc u x - u y ≤ (Real.exp (a * ρ ^ (m + 1)) - 1) * u y := h1
          _ ≤ (a * Real.exp (a * ρ) * ρ ^ (m + 1)) * oneSidedSupNorm u :=
              mul_le_mul hexp_bound (hux_le y) (hu.1 y) (by positivity)
          _ = a * Real.exp (a * ρ) * oneSidedSupNorm u * ρ ^ (m + 1) := by ring
      have hyx' : u y - u x ≤ a * Real.exp (a * ρ) * oneSidedSupNorm u * ρ ^ (m + 1) := by
        have h1 : u y - u x ≤ (Real.exp (a * ρ ^ (m + 1)) - 1) * u x := by
          linarith [hu.2 (m + 1) (Nat.succ_pos m) y x (fun k hk ↦ (hxy k hk).symm)]
        calc u y - u x ≤ (Real.exp (a * ρ ^ (m + 1)) - 1) * u x := h1
          _ ≤ (a * Real.exp (a * ρ) * ρ ^ (m + 1)) * oneSidedSupNorm u :=
              mul_le_mul hexp_bound (hux_le x) (hu.1 x) (by positivity)
          _ = a * Real.exp (a * ρ) * oneSidedSupNorm u * ρ ^ (m + 1) := by ring
      have habs : |u x - u y| ≤ a * Real.exp (a * ρ) * oneSidedSupNorm u * ρ ^ (m + 1) :=
        abs_le.mpr ⟨by linarith, hxy'⟩
      exact habs.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (oneSidedSupNorm_nonneg u))
        (pow_nonneg hρ0.le _)
  obtain ⟨hhol, _, hsemi, _⟩ := isOneSidedHolder_of_bounds hρ0 (oneSidedSupNorm_nonneg u) hH_nn
    habs_le hH
  exact ⟨hhol, hsemi⟩

private lemma oneSidedHolderNorm_sub_le_of_coneLE [Finite ι] [Nonempty ι]
    {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    {ρ a d α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {f g : OneSidedMarkovSpace T → ℝ} (hf : PosConeMem T ρ a f)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ1 : 1 ≤ Real.exp d * α)
    (hlo : ConeLE T ρ a (α • f) g) (hhi : ConeLE T ρ a g ((Real.exp d * α) • f)) :
    (∀ x, |g x - f x| ≤ (Real.exp d - 1) * f x) ∧
      oneSidedHolderNorm ρ (g - f) ≤
        (1 + max 2 (2 * a * Real.exp (a * ρ))) * (Real.exp d - 1) * oneSidedSupNorm f := by
  have hed1 : 1 ≤ Real.exp d := Real.one_le_exp hd
  have h1α : 1 - α ≤ Real.exp d - 1 := by nlinarith
  have hβ1' : Real.exp d * α - 1 ≤ Real.exp d - 1 := by nlinarith
  have hpt : ∀ x, |g x - f x| ≤ (Real.exp d - 1) * f x := fun x ↦ by
    have hxlo : α * f x ≤ g x := coneLE_pointwise hlo x
    have hxhi : g x ≤ Real.exp d * α * f x := coneLE_pointwise hhi x
    have hfx : 0 < f x := hf.1 x
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨hf_hol, _⟩ := coneMem_bddAbove hirr hρ0 hρ1 ha hf.2
  have hfx_le : ∀ x, f x ≤ oneSidedSupNorm f := fun x ↦
    (le_abs_self (f x)).trans (abs_apply_le_oneSidedSupNorm hf_hol x)
  have hS : ∀ x, |(g - f) x| ≤ (Real.exp d - 1) * oneSidedSupNorm f := fun x ↦
    (hpt x).trans (mul_le_mul_of_nonneg_left (hfx_le x) (by linarith))
  let u := g - α • f
  have hu_mem : ConeMem T ρ a u := hlo
  obtain ⟨hu_hol, _⟩ := coneMem_bddAbove hirr hρ0 hρ1 ha hu_mem
  have hu_sup : oneSidedSupNorm u ≤ (Real.exp d - 1) * oneSidedSupNorm f := by
    rw [oneSidedSupNorm_def]
    refine Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ ?_)
      (mul_nonneg (by linarith) (oneSidedSupNorm_nonneg f))
    dsimp only
    rw [abs_of_nonneg (hu_mem.1 x)]
    have hxhi : g x ≤ Real.exp d * α * f x := coneLE_pointwise hhi x
    have hfx : 0 < f x := hf.1 x
    have hαed : Real.exp d * α - α ≤ Real.exp d - 1 := by nlinarith
    have h1 : u x ≤ (Real.exp d - 1) * f x := by
      change g x - α * f x ≤ (Real.exp d - 1) * f x
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left (hfx_le x) (by linarith))
  have hH : ∀ n : ℕ, ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo n x y →
      |(g - f) x - (g - f) y| ≤
        max 2 (2 * a * Real.exp (a * ρ)) * (Real.exp d - 1) * oneSidedSupNorm f * ρ ^ n := by
    intro n x y hxy
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      have h1 : |(g - f) x - (g - f) y| ≤ 2 * ((Real.exp d - 1) * oneSidedSupNorm f) := by
        linarith [abs_sub ((g - f) x) ((g - f) y), hS x, hS y]
      have h2 := mul_le_mul_of_nonneg_right (le_max_left 2 (2 * a * Real.exp (a * ρ)))
        (mul_nonneg (by linarith : 0 ≤ Real.exp d - 1) (oneSidedSupNorm_nonneg f))
      linarith
    | succ m =>
      have hpow_le : ρ ^ (m + 1) ≤ ρ := by
        simpa [pow_one] using pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.succ_pos m)
      have hexp_bound : Real.exp (a * ρ ^ (m + 1)) - 1 ≤ a * Real.exp (a * ρ) * ρ ^ (m + 1) := by
        have ht : 0 ≤ a * ρ ^ (m + 1) := mul_nonneg ha (pow_nonneg hρ0.le _)
        calc Real.exp (a * ρ ^ (m + 1)) - 1
            ≤ (a * ρ ^ (m + 1)) * Real.exp (a * ρ ^ (m + 1)) := exp_sub_one_le_mul_exp _
          _ ≤ (a * ρ ^ (m + 1)) * Real.exp (a * ρ) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hpow_le ha)) ht
          _ = a * Real.exp (a * ρ) * ρ ^ (m + 1) := by ring
      have hdiff_cone : ∀ {v : OneSidedMarkovSpace T → ℝ} (hv : ConeMem T ρ a v)
          (hvh : IsOneSidedHolder ρ v),
          |v x - v y| ≤ a * Real.exp (a * ρ) * oneSidedSupNorm v * ρ ^ (m + 1) := by
        intro v hv hvh
        have hvle : ∀ z, v z ≤ oneSidedSupNorm v := fun z ↦
          (le_abs_self (v z)).trans (abs_apply_le_oneSidedSupNorm hvh z)
        have h1 : v x - v y ≤ a * Real.exp (a * ρ) * oneSidedSupNorm v * ρ ^ (m + 1) := by
          have ha1 : v x - v y ≤ (Real.exp (a * ρ ^ (m + 1)) - 1) * v y := by
            linarith [hv.2 (m + 1) (Nat.succ_pos m) x y hxy]
          calc v x - v y ≤ (Real.exp (a * ρ ^ (m + 1)) - 1) * v y := ha1
            _ ≤ (a * Real.exp (a * ρ) * ρ ^ (m + 1)) * oneSidedSupNorm v :=
                mul_le_mul hexp_bound (hvle y) (hv.1 y) (by positivity)
            _ = a * Real.exp (a * ρ) * oneSidedSupNorm v * ρ ^ (m + 1) := by ring
        have h2 : v y - v x ≤ a * Real.exp (a * ρ) * oneSidedSupNorm v * ρ ^ (m + 1) := by
          have ha2 : v y - v x ≤ (Real.exp (a * ρ ^ (m + 1)) - 1) * v x := by
            linarith [hv.2 (m + 1) (Nat.succ_pos m) y x (fun k hk ↦ (hxy k hk).symm)]
          calc v y - v x ≤ (Real.exp (a * ρ ^ (m + 1)) - 1) * v x := ha2
            _ ≤ (a * Real.exp (a * ρ) * ρ ^ (m + 1)) * oneSidedSupNorm v :=
                mul_le_mul hexp_bound (hvle x) (hv.1 x) (by positivity)
            _ = a * Real.exp (a * ρ) * oneSidedSupNorm v * ρ ^ (m + 1) := by ring
        exact abs_le.mpr ⟨by linarith, h1⟩
      have hdecomp : (g - f) x - (g - f) y = (u x - u y) - (1 - α) * (f x - f y) := by
        change (g x - f x) - (g y - f y) = (g x - α * f x - (g y - α * f y)) - (1 - α) * (f x - f y)
        ring
      rw [hdecomp]
      have hu_d := hdiff_cone hu_mem hu_hol
      have hf_d := hdiff_cone hf.2 hf_hol
      have h1 : |(u x - u y) - (1 - α) * (f x - f y)| ≤
          |u x - u y| + (1 - α) * |f x - f y| := by
        calc |(u x - u y) - (1 - α) * (f x - f y)|
            ≤ |u x - u y| + |(1 - α) * (f x - f y)| := abs_sub _ _
          _ = |u x - u y| + (1 - α) * |f x - f y| := by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1)]
      have h2 : |u x - u y| ≤
          a * Real.exp (a * ρ) * ((Real.exp d - 1) * oneSidedSupNorm f) * ρ ^ (m + 1) :=
        hu_d.trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_sup (by positivity)) (pow_nonneg hρ0.le _)
      have h3 : (1 - α) * |f x - f y| ≤
          (Real.exp d - 1) * (a * Real.exp (a * ρ) * oneSidedSupNorm f * ρ ^ (m + 1)) :=
        mul_le_mul h1α hf_d (abs_nonneg _) (by linarith)
      have h4 : |u x - u y| + (1 - α) * |f x - f y| ≤
          (2 * a * Real.exp (a * ρ)) * (Real.exp d - 1) * oneSidedSupNorm f * ρ ^ (m + 1) := by
        linarith
      have h5 : (2 * a * Real.exp (a * ρ)) * (Real.exp d - 1) * oneSidedSupNorm f * ρ ^ (m + 1) ≤
          max 2 (2 * a * Real.exp (a * ρ)) * (Real.exp d - 1) *
            oneSidedSupNorm f * ρ ^ (m + 1) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (by linarith)) (oneSidedSupNorm_nonneg f)) (pow_nonneg hρ0.le _)
      exact h1.trans (h4.trans h5)
  have hS0 : 0 ≤ (Real.exp d - 1) * oneSidedSupNorm f :=
    mul_nonneg (by linarith) (oneSidedSupNorm_nonneg f)
  have hH0 : 0 ≤ max 2 (2 * a * Real.exp (a * ρ)) * (Real.exp d - 1) * oneSidedSupNorm f := by
    have : (0 : ℝ) ≤ max 2 (2 * a * Real.exp (a * ρ)) := le_trans zero_le_two (le_max_left _ _)
    have := oneSidedSupNorm_nonneg f
    have : 0 ≤ Real.exp d - 1 := by linarith
    positivity
  obtain ⟨_, _, _, hnorm⟩ := isOneSidedHolder_of_bounds hρ0 hS0 hH0 hS hH
  refine ⟨hpt, hnorm.trans_eq (by ring)⟩

/-- Canonical cone parameter $a_\psi = 2 \rho (|\psi|_\rho + 1) / (1 - \rho) > 0$. -/
private noncomputable def coneParam {T : ι → ι → Prop} (ρ : ℝ)
    (ψ : OneSidedMarkovSpace T → ℝ) : ℝ :=
  2 * ρ * (oneSidedHolderSeminorm ρ ψ + 1) / (1 - ρ)

private lemma coneParam_pos {T : ι → ι → Prop} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ψ : OneSidedMarkovSpace T → ℝ) : 0 < coneParam ρ ψ := by
  dsimp [coneParam]
  have := oneSidedHolderSeminorm_nonneg hρ0 ψ
  exact div_pos (by positivity) (by linarith)

private lemma coneMem_sftBranchTransferOp [Fintype ι] {T : ι → ι → Prop}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {u : OneSidedMarkovSpace T → ℝ}
    (hu : ConeMem T ρ (coneParam ρ ψ) u) :
    ConeMem T ρ (((1 + ρ) / 2) * coneParam ρ ψ)
      (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) u) := by
  let a := coneParam ρ ψ
  let σ := (1 + ρ) / 2
  have ha_ineq : ρ * a + ρ * oneSidedHolderSeminorm ρ ψ ≤ σ * a := by
    have h1mρ : 0 < 1 - ρ := by linarith
    have ha_eq : (1 - ρ) * a = 2 * ρ * (oneSidedHolderSeminorm ρ ψ + 1) := by
      dsimp [a, coneParam]; field_simp [h1mρ.ne']
    have hσ_eq : (σ - ρ) * a = (1 - ρ) * a / 2 := by dsimp [σ]; ring
    linarith [hρ0]
  refine ⟨sftBranchTransferOp_nonneg (fun _ ↦ (Real.exp_pos _).le) hu.1, fun n hn x y hxy ↦ ?_⟩
  simp only [sftBranchTransferOp_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hx : x ∈ oneSidedBranchDomain T b
  · obtain ⟨hy, hxy'⟩ := oneSidedAgreesUpTo_oneSidedInverseBranch hn hxy hx
    rw [branchWeight_of_mem hx, branchWeight_of_mem hy]
    set x' := oneSidedInverseBranch T b x
    set y' := oneSidedInverseBranch T b y
    have hψ_diff : ψ x' ≤ ψ y' + oneSidedHolderSeminorm ρ ψ * ρ ^ (n + 1) := by
      linarith [(abs_le.mp (abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ hxy')).2]
    have hψ_exp : Real.exp (ψ x') ≤
        Real.exp (oneSidedHolderSeminorm ρ ψ * ρ ^ (n + 1)) * Real.exp (ψ y') := by
      rw [← Real.exp_add, add_comm]; exact Real.exp_le_exp.mpr hψ_diff
    have hu_exp : u x' ≤ Real.exp (a * ρ ^ (n + 1)) * u y' := hu.2 (n + 1) (by omega) x' y' hxy'
    have hcomb : (oneSidedHolderSeminorm ρ ψ + a) * ρ ^ (n + 1) ≤ (σ * a) * ρ ^ n := by
      rw [pow_succ]
      have h1 : (oneSidedHolderSeminorm ρ ψ + a) * (ρ ^ n * ρ) =
          (ρ * a + ρ * oneSidedHolderSeminorm ρ ψ) * ρ ^ n := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right ha_ineq (pow_nonneg hρ0.le n)
    calc Real.exp (ψ x') * u x'
        ≤ (Real.exp (oneSidedHolderSeminorm ρ ψ * ρ ^ (n + 1)) * Real.exp (ψ y')) *
            (Real.exp (a * ρ ^ (n + 1)) * u y') :=
          mul_le_mul hψ_exp hu_exp (hu.1 x') (by positivity)
      _ = Real.exp ((oneSidedHolderSeminorm ρ ψ + a) * ρ ^ (n + 1)) *
            (Real.exp (ψ y') * u y') := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ Real.exp ((σ * a) * ρ ^ n) * (Real.exp (ψ y') * u y') :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcomb)
            (mul_nonneg (Real.exp_pos _).le (hu.1 y'))
  · have hy : y ∉ oneSidedBranchDomain T b := fun hy ↦
      hx ((oneSidedAgreesUpTo_oneSidedInverseBranch hn (fun k hk ↦ (hxy k hk).symm) hy).1)
    rw [branchWeight_of_notMem hx, branchWeight_of_notMem hy, zero_mul, zero_mul, mul_zero]

private lemma posConeMem_sftBranchTransferOp [Fintype ι] [DecidableEq ι] {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {f : OneSidedMarkovSpace T → ℝ}
    (hf : PosConeMem T ρ (coneParam ρ ψ) f) :
    PosConeMem T ρ (((1 + ρ) / 2) * coneParam ρ ψ)
      (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) f) := by
  refine ⟨fun x ↦ ?_, coneMem_sftBranchTransferOp hρ0 hρ1 hψ hf.2⟩
  obtain ⟨b, hb⟩ := exists_predecessor_of_isPrimitive hprim (x.val 0)
  rw [sftBranchTransferOp_def]
  refine Finset.sum_pos' (fun a _ ↦
      mul_nonneg (branchWeight_nonneg (fun _ ↦ (Real.exp_pos _).le) a x) (hf.1 _).le)
    ⟨b, Finset.mem_univ b, ?_⟩
  rw [branchWeight_of_mem (mem_oneSidedBranchDomain_iff.mpr hb)]
  exact mul_pos (Real.exp_pos _) (hf.1 _)

private lemma posConeMem_sftBranchTransferOp_iterate [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {f : OneSidedMarkovSpace T → ℝ}
    (hf : PosConeMem T ρ (coneParam ρ ψ) f) :
    ∀ k : ℕ, PosConeMem T ρ (coneParam ρ ψ)
        ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[k] f) ∧
      (1 ≤ k → PosConeMem T ρ (((1 + ρ) / 2) * coneParam ρ ψ)
        ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[k] f)) := by
  have hσ_le : ((1 + ρ) / 2) * coneParam ρ ψ ≤ coneParam ρ ψ := by
    have ha := coneParam_pos hρ0 hρ1 ψ; nlinarith
  intro k
  induction k with
  | zero => exact ⟨hf, fun h ↦ absurd h (by omega)⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 := posConeMem_sftBranchTransferOp hprim hρ0 hρ1 hψ ih.1
    exact ⟨⟨h1.1, coneMem_mono hρ0 hσ_le h1.2⟩, fun _ ↦ h1⟩

private lemma coneLE_sftBranchTransferOp [Fintype ι] {T : ι → ι → Prop}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {u v : OneSidedMarkovSpace T → ℝ}
    (h : ConeLE T ρ (coneParam ρ ψ) u v) :
    ConeLE T ρ (coneParam ρ ψ)
      (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) u)
      (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) v) := by
  have hσ_le : ((1 + ρ) / 2) * coneParam ρ ψ ≤ coneParam ρ ψ := by
    have ha := coneParam_pos hρ0 hρ1 ψ; nlinarith
  have h1 := coneMem_mono hρ0 hσ_le (coneMem_sftBranchTransferOp hρ0 hρ1 hψ h)
  rwa [show sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) (v - u) =
      sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) v -
        sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) u from
    funext fun x ↦ sftBranchTransferOp_sub T _ v u x] at h1

private lemma coneLE_sftBranchTransferOp_iterate [Fintype ι] {T : ι → ι → Prop}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {u v : OneSidedMarkovSpace T → ℝ}
    (h : ConeLE T ρ (coneParam ρ ψ) u v) (k : ℕ) :
    ConeLE T ρ (coneParam ρ ψ)
      ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[k] u)
      ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[k] v) := by
  induction k with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact coneLE_sftBranchTransferOp hρ0 hρ1 hψ ih

private lemma exists_ratio_bound_iterate_N [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) :
    ∃ (N : ℕ) (K₀ : ℝ), 1 ≤ N ∧ 0 ≤ K₀ ∧
      ∀ f : OneSidedMarkovSpace T → ℝ, PosConeMem T ρ (coneParam ρ ψ) f →
        ∀ x y : OneSidedMarkovSpace T,
          (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] f x ≤
            Real.exp K₀ * (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] f y := by
  classical
  obtain ⟨N, hN_pos, hMN_pos⟩ := hprim.exists_pos_pow
  let M := Matrix.transitionMatrix ℝ T
  let MN := M ^ N
  let P : Finset (ι × ι) := Finset.univ
  have hPne : P.Nonempty := Finset.univ_nonempty
  let cmin : ℝ := P.inf' hPne (fun p ↦ MN p.1 p.2)
  let cmax : ℝ := P.sup' hPne (fun p ↦ MN p.1 p.2)
  have hcmin_pos : 0 < cmin := (Finset.lt_inf'_iff hPne).mpr fun p _ ↦ hMN_pos p.1 p.2
  have hcmin_le : ∀ i j, cmin ≤ MN i j := fun i j ↦
    Finset.inf'_le (fun p : ι × ι ↦ MN p.1 p.2) (Finset.mem_univ (i, j))
  have hcmax_ge : ∀ i j, MN i j ≤ cmax := fun i j ↦
    Finset.le_sup' (fun p : ι × ι ↦ MN p.1 p.2) (Finset.mem_univ (i, j))
  have hcmin_le_cmax : cmin ≤ cmax :=
    (hcmin_le (Classical.arbitrary ι) (Classical.arbitrary ι)).trans (hcmax_ge _ _)
  let a := coneParam ρ ψ
  have ha : 0 < a := coneParam_pos hρ0 hρ1 ψ
  let Bψ := oneSidedSupNorm ψ
  have hBψ : 0 ≤ Bψ := oneSidedSupNorm_nonneg ψ
  let K₀ : ℝ := Real.log (cmax / cmin) + 2 * (N : ℝ) * Bψ + 2 * a * ρ
  have hK₀ : 0 ≤ K₀ := by
    have hlog : 0 ≤ Real.log (cmax / cmin) :=
      Real.log_nonneg ((one_le_div hcmin_pos).mpr hcmin_le_cmax)
    dsimp [K₀]; positivity
  refine ⟨N, K₀, hN_pos, hK₀, fun f hf x y ↦ ?_⟩
  let z : ι → OneSidedMarkovSpace T := fun b ↦
    (exists_oneSided_val_zero hprim.isIrreducible b).choose
  have hz : ∀ b, (z b).val 0 = b := fun b ↦
    (exists_oneSided_val_zero hprim.isIrreducible b).choose_spec
  let vlo : ι → ℝ := fun b ↦ Real.exp (-(a * ρ)) * f (z b)
  let vhi : ι → ℝ := fun b ↦ Real.exp (a * ρ) * f (z b)
  have hlo : ∀ w, vlo (w.val 0) ≤ f w := fun w ↦ by
    dsimp [vlo]
    have hagr : OneSidedAgreesUpTo 1 (z (w.val 0)) w := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; exact hz (w.val 0)
    have h1 := hf.2.2 1 le_rfl (z (w.val 0)) w hagr
    rw [pow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(a * ρ))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
  have hhi : ∀ w, f w ≤ vhi (w.val 0) := fun w ↦ by
    dsimp [vhi]
    have hagr : OneSidedAgreesUpTo 1 w (z (w.val 0)) := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; exact (hz (w.val 0)).symm
    simpa [pow_one] using hf.2.2 1 le_rfl w (z (w.val 0)) hagr
  have hbx := (sftBranchTransferOp_iterate_vecMul_bounds (abs_apply_le_oneSidedSupNorm hψ)
    (fun b ↦ mul_nonneg (Real.exp_pos _).le (hf.1 _).le)
    (fun b ↦ mul_nonneg (Real.exp_pos _).le (hf.1 _).le) hlo hhi N x).2
  have hby := (sftBranchTransferOp_iterate_vecMul_bounds (abs_apply_le_oneSidedSupNorm hψ)
    (fun b ↦ mul_nonneg (Real.exp_pos _).le (hf.1 _).le)
    (fun b ↦ mul_nonneg (Real.exp_pos _).le (hf.1 _).le) hlo hhi N y).1
  let S : ℝ := ∑ b : ι, f (z b)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun b _ ↦ (hf.1 _).le
  have hvhi_le : (vhi ᵥ* MN) (x.val 0) ≤ Real.exp (a * ρ) * cmax * S := by
    rw [show (vhi ᵥ* MN) (x.val 0) = ∑ b : ι, Real.exp (a * ρ) * f (z b) * MN b (x.val 0) from rfl,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hcmax_ge b (x.val 0))
      (mul_nonneg (Real.exp_pos (a * ρ)).le (hf.1 (z b)).le)
    linarith
  have hvlo_ge : Real.exp (-(a * ρ)) * cmin * S ≤ (vlo ᵥ* MN) (y.val 0) := by
    rw [show (vlo ᵥ* MN) (y.val 0) =
        ∑ b : ι, Real.exp (-(a * ρ)) * f (z b) * MN b (y.val 0) from rfl,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hcmin_le b (y.val 0))
      (mul_nonneg (Real.exp_pos (-(a * ρ))).le (hf.1 (z b)).le)
    linarith
  have hK₀_exp : Real.exp K₀ =
      (cmax / cmin) * Real.exp (2 * (N : ℝ) * Bψ) * Real.exp (2 * a * ρ) := by
    dsimp [K₀]
    rw [Real.exp_add, Real.exp_add,
      Real.exp_log (div_pos (hcmin_pos.trans_le hcmin_le_cmax) hcmin_pos)]
  calc (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] f x
      ≤ Real.exp ((N : ℝ) * Bψ) * (vhi ᵥ* MN) (x.val 0) := hbx
    _ ≤ Real.exp ((N : ℝ) * Bψ) * (Real.exp (a * ρ) * cmax * S) :=
        mul_le_mul_of_nonneg_left hvhi_le (Real.exp_pos _).le
    _ = Real.exp K₀ * (Real.exp (-(N : ℝ) * Bψ) * (Real.exp (-(a * ρ)) * cmin * S)) := by
        rw [hK₀_exp]
        have h1 : Real.exp (2 * (N : ℝ) * Bψ) * Real.exp (-(N : ℝ) * Bψ) =
            Real.exp ((N : ℝ) * Bψ) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (2 * a * ρ) * Real.exp (-(a * ρ)) = Real.exp (a * ρ) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : (cmax / cmin) * cmin = cmax := div_mul_cancel₀ cmax hcmin_pos.ne'
        calc Real.exp ((N : ℝ) * Bψ) * (Real.exp (a * ρ) * cmax * S)
            = (Real.exp (2 * (N : ℝ) * Bψ) * Real.exp (-(N : ℝ) * Bψ)) *
                ((Real.exp (2 * a * ρ) * Real.exp (-(a * ρ))) * ((cmax / cmin) * cmin) * S) := by
              rw [h1, h2, h3]
          _ = (cmax / cmin) * Real.exp (2 * (N : ℝ) * Bψ) * Real.exp (2 * a * ρ) *
                (Real.exp (-(N : ℝ) * Bψ) * (Real.exp (-(a * ρ)) * cmin * S)) := by ring
    _ ≤ Real.exp K₀ * (Real.exp (-(N : ℝ) * Bψ) * (vlo ᵥ* MN) (y.val 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvlo_ge (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ ≤ Real.exp K₀ * (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] f y :=
        mul_le_mul_of_nonneg_left hby (Real.exp_pos _).le

private lemma coneClose_of_subcone_ratio {T : ι → ι → Prop}
    {ρ a σ K₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hK₀ : 0 ≤ K₀) (x₀ : OneSidedMarkovSpace T)
    {f g : OneSidedMarkovSpace T → ℝ}
    (hf : PosConeMem T ρ (σ * a) f) (hg : PosConeMem T ρ (σ * a) g)
    (hfrat : ∀ x y, f x ≤ Real.exp K₀ * f y) (hgrat : ∀ x y, g x ≤ Real.exp K₀ * g y) :
    ConeClose T ρ a f g
      (4 * K₀ + 2 * Real.log (Real.exp (a * ρ) * (1 + σ) / (1 - σ))) := by
  let c₁ : ℝ := (1 - σ) / (Real.exp (a * ρ) * (1 + σ))
  have hc₁_pos : 0 < c₁ := div_pos (by linarith) (by positivity)
  have hc₁_lt_one : c₁ < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : 1 ≤ Real.exp (a * ρ) := Real.one_le_exp (by positivity)
    nlinarith
  have hc₁_inv : c₁⁻¹ = Real.exp (a * ρ) * (1 + σ) / (1 - σ) := by
    dsimp [c₁]; rw [inv_div]
  let D : ℝ := 4 * K₀ + 2 * Real.log (Real.exp (a * ρ) * (1 + σ) / (1 - σ))
  have hlog_pos : 0 < Real.log (Real.exp (a * ρ) * (1 + σ) / (1 - σ)) := by
    rw [← hc₁_inv]; exact Real.log_pos (one_lt_inv_iff₀.mpr ⟨hc₁_pos, hc₁_lt_one⟩)
  have hD_pos : 0 < D := by dsimp [D]; linarith
  let r : ℝ := g x₀ / f x₀
  have hr_pos : 0 < r := div_pos (hg.1 x₀) (hf.1 x₀)
  have hratio_lo : ∀ z, Real.exp (-(2 * K₀)) * r * f z ≤ g z := fun z ↦ by
    have h1 : f z ≤ Real.exp K₀ * f x₀ := hfrat z x₀
    have h2 : g x₀ ≤ Real.exp K₀ * g z := hgrat x₀ z
    have h3 : g x₀ * f z ≤ Real.exp (2 * K₀) * (g z * f x₀) := by
      have he2 : Real.exp (2 * K₀) = Real.exp K₀ * Real.exp K₀ := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he2]
      calc g x₀ * f z ≤ (Real.exp K₀ * g z) * (Real.exp K₀ * f x₀) :=
            mul_le_mul h2 h1 (hf.1 z).le (mul_nonneg (Real.exp_pos _).le (hg.1 z).le)
        _ = Real.exp K₀ * Real.exp K₀ * (g z * f x₀) := by ring
    have h4 : r * f z ≤ Real.exp (2 * K₀) * g z := by
      dsimp [r]; rw [div_mul_eq_mul_div, div_le_iff₀ (hf.1 x₀)]; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(2 * K₀))).le
    rwa [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h5
  have hratio_hi : ∀ z, g z ≤ Real.exp (2 * K₀) * r * f z := fun z ↦ by
    have h1 : f x₀ ≤ Real.exp K₀ * f z := hfrat x₀ z
    have h2 : g z ≤ Real.exp K₀ * g x₀ := hgrat z x₀
    have he2 : Real.exp (2 * K₀) = Real.exp K₀ * Real.exp K₀ := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : g z * f x₀ ≤ Real.exp (2 * K₀) * (g x₀ * f z) := by
      rw [he2]
      calc g z * f x₀ ≤ (Real.exp K₀ * g x₀) * (Real.exp K₀ * f z) :=
            mul_le_mul h2 h1 (hf.1 x₀).le (mul_nonneg (Real.exp_pos _).le (hg.1 x₀).le)
        _ = Real.exp K₀ * Real.exp K₀ * (g x₀ * f z) := by ring
    dsimp [r]
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (hf.1 x₀)]
    linarith
  have hsubcone_ineq : ∀ {u v : OneSidedMarkovSpace T → ℝ} {γ : ℝ},
      PosConeMem T ρ (σ * a) u → PosConeMem T ρ (σ * a) v →
      0 < γ → (∀ z, γ * u z ≤ c₁ * v z) → ConeLE T ρ a (γ • u) v := by
    intro u v γ hu hv hγ hγle
    refine ⟨fun x ↦ ?_, fun n hn x y hxy ↦ ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
      have := hγle x; have := hv.1 x; nlinarith
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      let t : ℝ := a * ρ ^ n
      have ht_pos : 0 < t := mul_pos ha (pow_pos hρ0 n)
      have ht_le : t ≤ a * ρ :=
        mul_le_mul_of_nonneg_left
          (by simpa [pow_one] using pow_le_pow_of_le_one hρ0.le hρ1.le hn) ha.le
      have hv_lo : (1 - σ) * t * v y ≤ Real.exp t * v y - v x := by
        have h1 : v x ≤ Real.exp (σ * t) * v y := by
          simpa [t, mul_assoc] using hv.2.2 n hn x y hxy
        have h2 : (1 - σ) * t ≤ Real.exp ((1 - σ) * t) - 1 := by
          linarith [Real.add_one_le_exp ((1 - σ) * t)]
        have h3 : 1 ≤ Real.exp (σ * t) := Real.one_le_exp (by positivity)
        have h4 : Real.exp t - Real.exp (σ * t) =
            Real.exp (σ * t) * (Real.exp ((1 - σ) * t) - 1) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        have h5 : (1 - σ) * t ≤ Real.exp t - Real.exp (σ * t) := by
          rw [h4]; nlinarith [mul_nonneg (sub_nonneg.mpr hσ1.le) ht_pos.le]
        nlinarith [hv.1 y]
      have hu_hi : Real.exp t * u y - u x ≤ Real.exp (a * ρ) * (1 + σ) * t * u y := by
        have h1 : u y ≤ Real.exp (σ * t) * u x := by
          simpa [t, mul_assoc] using hu.2.2 n hn y x (fun k hk ↦ (hxy k hk).symm)
        have h2 : Real.exp (-(σ * t)) * u y ≤ u x := by
          calc Real.exp (-(σ * t)) * u y
              ≤ Real.exp (-(σ * t)) * (Real.exp (σ * t) * u x) :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = Real.exp (-(σ * t) + σ * t) * u x := by rw [← mul_assoc, ← Real.exp_add]
            _ = u x := by rw [neg_add_cancel, Real.exp_zero, one_mul]
        have h3 : 1 - Real.exp (-((1 + σ) * t)) ≤ (1 + σ) * t := by
          linarith [Real.add_one_le_exp (-((1 + σ) * t))]
        have h4 : Real.exp t - Real.exp (-(σ * t)) =
            Real.exp t * (1 - Real.exp (-((1 + σ) * t))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        have h5 : Real.exp t - Real.exp (-(σ * t)) ≤ Real.exp (a * ρ) * (1 + σ) * t := by
          rw [h4]
          calc Real.exp t * (1 - Real.exp (-((1 + σ) * t)))
              ≤ Real.exp (a * ρ) * ((1 + σ) * t) :=
                mul_le_mul (Real.exp_le_exp.mpr ht_le) h3
                  (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (Real.exp_pos _).le
            _ = Real.exp (a * ρ) * (1 + σ) * t := by ring
        nlinarith [hu.1 y]
      have hγu : γ * (Real.exp t * u y - u x) ≤ Real.exp t * v y - v x := by
        calc γ * (Real.exp t * u y - u x)
            ≤ γ * (Real.exp (a * ρ) * (1 + σ) * t * u y) := mul_le_mul_of_nonneg_left hu_hi hγ.le
          _ = Real.exp (a * ρ) * (1 + σ) * t * (γ * u y) := by ring
          _ ≤ Real.exp (a * ρ) * (1 + σ) * t * (c₁ * v y) :=
              mul_le_mul_of_nonneg_left (hγle y) (by positivity)
          _ = (1 - σ) * t * v y := by
              dsimp [c₁]; field_simp [show Real.exp (a * ρ) * (1 + σ) ≠ 0 by positivity]
          _ ≤ Real.exp t * v y - v x := hv_lo
      change v x - γ * u x ≤ Real.exp t * (v y - γ * u y)
      linarith
  let α : ℝ := c₁ * Real.exp (-(2 * K₀)) * r
  have hα_pos : 0 < α := by positivity
  have hlo : ConeLE T ρ a (α • f) g :=
    hsubcone_ineq hf hg hα_pos fun z ↦ by
      calc α * f z = c₁ * (Real.exp (-(2 * K₀)) * r * f z) := by dsimp [α]; ring
        _ ≤ c₁ * g z := mul_le_mul_of_nonneg_left (hratio_lo z) hc₁_pos.le
  have hhi_inv : ConeLE T ρ a ((c₁ * Real.exp (-(2 * K₀)) * r⁻¹) • g) f :=
    hsubcone_ineq hg hf (by positivity) fun z ↦ by
      have h1 := hratio_hi z
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(2 * K₀))).le
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
      have h3 : r⁻¹ * (Real.exp (-(2 * K₀)) * g z) ≤ r⁻¹ * (r * f z) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hr_pos).le
      rw [← mul_assoc r⁻¹ r, inv_mul_cancel₀ hr_pos.ne', one_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hc₁_pos.le
      calc c₁ * Real.exp (-(2 * K₀)) * r⁻¹ * g z
          = c₁ * (r⁻¹ * (Real.exp (-(2 * K₀)) * g z)) := by ring
        _ ≤ c₁ * f z := h4
  have hhi : ConeLE T ρ a g ((Real.exp D * α) • f) := by
    let β : ℝ := Real.exp D * α
    have hβ_eq : β = (c₁ * Real.exp (-(2 * K₀)) * r⁻¹)⁻¹ := by
      have hD_exp : Real.exp D = Real.exp (4 * K₀) * (c₁⁻¹) ^ 2 := by
        dsimp [D]
        rw [Real.exp_add, show (2 : ℝ) * Real.log (Real.exp (a * ρ) * (1 + σ) / (1 - σ)) =
            Real.log ((c₁⁻¹) ^ 2) by
          rw [hc₁_inv, Real.log_pow]; ring]
        rw [Real.exp_log (sq_pos_of_pos (inv_pos.mpr hc₁_pos))]
      dsimp [β, α]
      rw [hD_exp]
      have he4 : Real.exp (4 * K₀) * Real.exp (-(2 * K₀)) = Real.exp (2 * K₀) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : (Real.exp (-(2 * K₀)))⁻¹ = Real.exp (2 * K₀) := by
        rw [Real.exp_neg, inv_inv]
      rw [mul_inv, mul_inv, inv_inv, he2]
      calc Real.exp (4 * K₀) * (c₁⁻¹) ^ 2 * (c₁ * Real.exp (-(2 * K₀)) * r)
          = (Real.exp (4 * K₀) * Real.exp (-(2 * K₀))) * (c₁⁻¹ * (c₁⁻¹ * c₁)) * r := by ring
        _ = Real.exp (2 * K₀) * c₁⁻¹ * r := by rw [he4, inv_mul_cancel₀ hc₁_pos.ne', mul_one]
        _ = c₁⁻¹ * Real.exp (2 * K₀) * r := by ring
    have hpos_inv : 0 < c₁ * Real.exp (-(2 * K₀)) * r⁻¹ := by positivity
    have hscaled := coneLE_smul_of_nonneg (inv_pos.mpr hpos_inv).le hhi_inv
    rw [show (c₁ * Real.exp (-(2 * K₀)) * r⁻¹)⁻¹ • ((c₁ * Real.exp (-(2 * K₀)) * r⁻¹) • g) = g from
      funext fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hpos_inv.ne', one_mul], ← hβ_eq] at hscaled
    exact hscaled
  exact ⟨hD_pos.le, α, hα_pos, hlo, hhi⟩

private lemma birkhoff_contraction_step [Fintype ι] {T : ι → ι → Prop}
    {ρ a D : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hD : 0 < D)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (ha_eq : a = coneParam ρ ψ) {N : ℕ}
    (hdiam : ∀ f g, PosConeMem T ρ a f → PosConeMem T ρ a g →
      ConeClose T ρ a
        ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[N] f)
        ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[N] g) D)
    {f g : OneSidedMarkovSpace T → ℝ} (hf : PosConeMem T ρ a f) (hg : PosConeMem T ρ a g)
    {d : ℝ} (hfg : ConeClose T ρ a f g d) :
    ConeClose T ρ a
      ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[N] f)
      ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[N] g)
      ((((Real.exp (D / 2) - 1) / (Real.exp (D / 2) + 1) + 1) / 2) * d) := by
  let L := sftBranchTransferOp T (fun y ↦ Real.exp (ψ y))
  let Λ : ℝ := (Real.exp (D / 2) - 1) / (Real.exp (D / 2) + 1)
  have hΛ : Λ ∈ Set.Ioo (0 : ℝ) 1 := birkhoff_factor_mem_Ioo hD
  let Λ' : ℝ := (Λ + 1) / 2
  have hΛ'_pos : 0 < Λ' := by dsimp [Λ']; linarith [hΛ.1]
  obtain ⟨hd, α, hα, hlo, hhi⟩ := hfg
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rw [Real.exp_zero, one_mul] at hhi
    have heq : g = α • f := (coneLE_antisymm hlo hhi).symm
    rw [heq, mul_zero]
    refine ⟨le_rfl, α, hα, ?_, ?_⟩
    · rw [show L^[N] (α • f) = α • L^[N] f from
        funext fun x ↦ sftBranchTransferOp_iterate_smul T _ α f N x]
      exact coneLE_refl _
    · rw [Real.exp_zero, one_mul, show L^[N] (α • f) = α • L^[N] f from
        funext fun x ↦ sftBranchTransferOp_iterate_smul T _ α f N x]
      exact coneLE_refl _
  · let ε : ℝ := (Λ' - Λ) / (2 * Λ) * d
    have hε_pos : 0 < ε := by
      have hdiff : 0 < Λ' - Λ := by dsimp [Λ']; linarith [hΛ.2]
      dsimp [ε]; exact mul_pos (div_pos hdiff (by linarith [hΛ.1])) hd_pos
    let α' : ℝ := Real.exp (-ε) * α
    let β' : ℝ := Real.exp (d + ε) * α
    have hα'_pos : 0 < α' := mul_pos (Real.exp_pos _) hα
    have hα'_lt : α' < α := by
      have h1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      dsimp [α']; nlinarith
    have hβ'_gt : Real.exp d * α < β' := by
      have h1 : Real.exp d < Real.exp (d + ε) := Real.exp_lt_exp.mpr (by linarith)
      dsimp [β']; nlinarith
    let u := g - α' • f
    let v := β' • f - g
    have hu_pos : PosConeMem T ρ a u := by
      have hdecomp : u = (g - α • f) + (α - α') • f := funext fun x ↦ by
        change g x - α' * f x = (g x - α * f x) + (α - α') * f x; ring
      rw [hdecomp]
      exact ⟨fun x ↦ add_pos_of_nonneg_of_pos (hlo.1 x) (mul_pos (by linarith) (hf.1 x)),
        coneMem_add hlo (coneMem_smul (by linarith) hf.2)⟩
    have hv_pos : PosConeMem T ρ a v := by
      have hdecomp : v = ((Real.exp d * α) • f - g) + (β' - Real.exp d * α) • f :=
        funext fun x ↦ by
          change β' * f x - g x = (Real.exp d * α * f x - g x) + (β' - Real.exp d * α) * f x
          ring
      rw [hdecomp]
      exact ⟨fun x ↦ add_pos_of_nonneg_of_pos (hhi.1 x) (mul_pos (by linarith) (hf.1 x)),
        coneMem_add hhi (coneMem_smul (by linarith) hf.2)⟩
    obtain ⟨_, p, hp, hplo, hphi⟩ := hdiam u v hu_pos hv_pos
    have hLu : L^[N] u = L^[N] g - α' • L^[N] f := funext fun x ↦ by
      dsimp [u]
      rw [sftBranchTransferOp_iterate_sub, sftBranchTransferOp_iterate_smul]
    have hLv : L^[N] v = β' • L^[N] f - L^[N] g := funext fun x ↦ by
      dsimp [v]
      rw [sftBranchTransferOp_iterate_sub, sftBranchTransferOp_iterate_smul]
    rw [hLu, hLv] at hplo hphi
    let q : ℝ := Real.exp D * p
    have hq_pos : 0 < q := mul_pos (Real.exp_pos D) hp
    have h1p : 0 < 1 + p := by linarith
    have h1q : 0 < 1 + q := by linarith
    let γlo : ℝ := (β' + q * α') / (1 + q)
    let γhi : ℝ := (β' + p * α') / (1 + p)
    have hγlo_pos : 0 < γlo := div_pos (by positivity) h1q
    have hL_hi : ConeLE T ρ a (L^[N] g) (γhi • L^[N] f) := by
      have h1 := coneMem_smul (inv_pos.mpr h1p).le hplo
      refine Eq.mp (congrArg (ConeMem T ρ a) (funext fun x ↦ ?_)) h1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [γhi]; field_simp [h1p.ne']; ring
    have hL_lo : ConeLE T ρ a (γlo • L^[N] f) (L^[N] g) := by
      have h1 := coneMem_smul (inv_pos.mpr h1q).le hphi
      refine Eq.mp (congrArg (ConeMem T ρ a) (funext fun x ↦ ?_)) h1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [γlo, q]; field_simp [h1q.ne']; ring
    let r : ℝ := β' / α'
    have hr_eq : r = Real.exp (d + 2 * ε) := by
      dsimp [r, β', α']
      rw [mul_div_mul_right _ _ hα.ne', ← Real.exp_sub]; congr 1; ring
    have hr_gt_one : 1 < r := by rw [hr_eq]; exact Real.one_lt_exp_iff.mpr (by linarith)
    have hM_ge_one : 1 ≤ Real.exp D := Real.one_le_exp hD.le
    have hratio_eq : γhi / γlo =
        ((r + p) / (1 + p)) / ((r + Real.exp D * p) / (1 + Real.exp D * p)) := by
      dsimp [γhi, γlo, q, r]
      field_simp [h1p.ne', h1q.ne', hα'_pos.ne',
        show β' + Real.exp D * p * α' ≠ 0 by positivity,
        show β' / α' + Real.exp D * p ≠ 0 by positivity]
    have hratio_le : γhi / γlo ≤ Real.exp (Λ' * d) := by
      have h1 := birkhoff_ratio_bound hr_gt_one hM_ge_one hp
      rw [← hratio_eq] at h1
      let q0 : ℝ := (Real.exp ((d + 2 * ε + D) / 2) + 1) /
        (Real.exp (D / 2) + Real.exp ((d + 2 * ε) / 2))
      have hq0_pos : 0 < q0 := by dsimp [q0]; positivity
      have hsq_eq : ((Real.sqrt (r * Real.exp D) + 1) /
          (Real.sqrt (Real.exp D) + Real.sqrt r)) ^ 2 = Real.exp (2 * Real.log q0) := by
        have hs1 : Real.sqrt (r * Real.exp D) = Real.exp ((d + 2 * ε + D) / 2) := by
          rw [hr_eq, ← Real.exp_add, ← Real.exp_half]
        have hs2 : Real.sqrt (Real.exp D) = Real.exp (D / 2) := (Real.exp_half D).symm
        have hs3 : Real.sqrt r = Real.exp ((d + 2 * ε) / 2) := by
          rw [hr_eq, ← Real.exp_half]
        rw [hs1, hs2, hs3, show (2 : ℝ) * Real.log q0 = ((2 : ℕ) : ℝ) * Real.log q0 by norm_num,
          ← Real.log_pow, Real.exp_log (sq_pos_of_pos hq0_pos)]
      rw [hsq_eq] at h1
      have h2 := birkhoff_log_contraction hD.le (by linarith : 0 ≤ d + 2 * ε)
      have h3 : Λ * (d + 2 * ε) = Λ' * d := by
        dsimp [ε]; field_simp [hΛ.1.ne']; ring
      calc γhi / γlo
          ≤ Real.exp (2 * Real.log ((Real.exp ((d + 2 * ε + D) / 2) + 1) /
              (Real.exp (D / 2) + Real.exp ((d + 2 * ε) / 2)))) := h1
        _ ≤ Real.exp (Λ * (d + 2 * ε)) := Real.exp_le_exp.mpr h2
        _ = Real.exp (Λ' * d) := by rw [h3]
    have hγhi_le : γhi ≤ Real.exp (Λ' * d) * γlo := (div_le_iff₀ hγlo_pos).mp hratio_le
    have hLf_mem : ConeMem T ρ a (L^[N] f) := by
      subst ha_eq
      have h0 : ConeLE T ρ (coneParam ρ ψ) 0 f := by simpa [ConeLE] using hf.2
      have h1 := coneLE_sftBranchTransferOp_iterate hρ0 hρ1 hψ h0 N
      have h0N : L^[N] 0 = 0 := funext (sftBranchTransferOp_iterate_zero T _ N)
      have hsub : L^[N] f - L^[N] 0 = L^[N] f := by rw [h0N, sub_zero]
      exact hsub ▸ h1
    exact ⟨mul_nonneg hΛ'_pos.le hd, γlo, hγlo_pos, hL_lo,
      coneLE_trans hL_hi (coneLE_smul_le_smul hγhi_le hLf_mem)⟩

private lemma exists_cone_contraction [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) :
    ∃ (N : ℕ) (K₀ C₀ θ₀ : ℝ), 1 ≤ N ∧ 0 ≤ K₀ ∧ 0 < C₀ ∧ θ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ f, PosConeMem T ρ (coneParam ρ ψ) f → ∀ x y,
        (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] f x ≤
          Real.exp K₀ * (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[N] f y) ∧
      ∀ n : ℕ, N ≤ n → ∀ f g, PosConeMem T ρ (coneParam ρ ψ) f →
        PosConeMem T ρ (coneParam ρ ψ) g →
          ConeClose T ρ (coneParam ρ ψ)
            ((sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[n] f)
            ((sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)))^[n] g)
            (C₀ * θ₀ ^ n) := by
  let L := sftBranchTransferOp T (fun z ↦ Real.exp (ψ z))
  let a := coneParam ρ ψ
  have ha : 0 < a := coneParam_pos hρ0 hρ1 ψ
  let σ : ℝ := (1 + ρ) / 2
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hσ1 : σ < 1 := by dsimp [σ]; linarith
  obtain ⟨N, K₀, hN1, hK₀, hrat⟩ := exists_ratio_bound_iterate_N hprim hρ0 hρ1 hψ
  obtain ⟨x₀⟩ := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  let D : ℝ := 4 * K₀ + 2 * Real.log (Real.exp (a * ρ) * (1 + σ) / (1 - σ))
  have hD_pos : 0 < D := by
    have h1 : 1 < Real.exp (a * ρ) * (1 + σ) / (1 - σ) := by
      rw [one_lt_div (by linarith)]
      have he : 1 ≤ Real.exp (a * ρ) := Real.one_le_exp (by positivity)
      nlinarith
    have hlog : 0 < Real.log (Real.exp (a * ρ) * (1 + σ) / (1 - σ)) := Real.log_pos h1
    dsimp [D]; linarith
  have hdiam : ∀ f g, PosConeMem T ρ a f → PosConeMem T ρ a g →
      ConeClose T ρ a (L^[N] f) (L^[N] g) D := fun f g hf hg ↦
    coneClose_of_subcone_ratio hρ0 hρ1 ha hσ0 hσ1 hK₀ x₀
      ((posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hf N).2 hN1)
      ((posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hg N).2 hN1)
      (hrat f hf) (hrat g hg)
  let Λ : ℝ := (Real.exp (D / 2) - 1) / (Real.exp (D / 2) + 1)
  have hΛ : Λ ∈ Set.Ioo (0 : ℝ) 1 := birkhoff_factor_mem_Ioo hD_pos
  let Λ' : ℝ := (Λ + 1) / 2
  have hΛ'0 : 0 < Λ' := by dsimp [Λ']; linarith [hΛ.1]
  have hΛ'1 : Λ' < 1 := by dsimp [Λ']; linarith [hΛ.2]
  have hmult : ∀ k : ℕ, 1 ≤ k → ∀ f g, PosConeMem T ρ a f → PosConeMem T ρ a g →
      ConeClose T ρ a (L^[k * N] f) (L^[k * N] g) (Λ' ^ (k - 1) * D) := by
    intro k
    induction k with
    | zero => intro hk; exact absurd hk (by omega)
    | succ m ih =>
      intro _ f g hf hg
      cases m with
      | zero => simpa using hdiam f g hf hg
      | succ j =>
        have hstep := ih (Nat.succ_pos j) f g hf hg
        have hcomp : ∀ u, L^[((j + 1) + 1) * N] u = L^[N] (L^[(j + 1) * N] u) := fun u ↦ by
          rw [show ((j + 1) + 1) * N = N + (j + 1) * N by ring, Function.iterate_add_apply]
        rw [hcomp f, hcomp g, show (j + 1 + 1) - 1 = (j + 1 - 1) + 1 by omega, pow_succ',
          mul_assoc]
        exact birkhoff_contraction_step hρ0 hρ1 hD_pos hψ rfl hdiam
          (posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hf ((j + 1) * N)).1
          (posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hg ((j + 1) * N)).1
          hstep
  let θ₀ : ℝ := Λ' ^ ((N : ℝ)⁻¹)
  have hθ₀0 : 0 < θ₀ := Real.rpow_pos_of_pos hΛ'0 _
  have hθ₀1 : θ₀ < 1 := Real.rpow_lt_one hΛ'0.le hΛ'1 (inv_pos.mpr (Nat.cast_pos.mpr hN1))
  let C₀ : ℝ := (Λ'⁻¹) ^ 2 * D
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨N, K₀, C₀, θ₀, hN1, hK₀, hC₀_pos, ⟨hθ₀0, hθ₀1⟩, hrat, fun n hn f g hf hg ↦ ?_⟩
  let k : ℕ := n / N
  let r : ℕ := n % N
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hN1).mpr (by simpa using hn)
  have hnr : k * N + r = n := by rw [mul_comm]; exact Nat.div_add_mod n N
  have hsplit : ∀ u, L^[n] u = L^[k * N] (L^[r] u) := fun u ↦ by
    rw [← hnr, Function.iterate_add_apply]
  have hc1 := hmult k hk1 (L^[r] f) (L^[r] g)
    (posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hf r).1
    (posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hg r).1
  rw [← hsplit f, ← hsplit g] at hc1
  have hbound : Λ' ^ (k - 1) * D ≤ C₀ * θ₀ ^ n := by
    have hpow_le : Λ' ^ (k - 1) ≤ (Λ'⁻¹) ^ 2 * θ₀ ^ n := by
      have hθn : θ₀ ^ n = Λ' ^ ((n : ℝ) / (N : ℝ)) := by
        dsimp [θ₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ'0.le, inv_mul_eq_div]
      have hdiv_le : (n : ℝ) / (N : ℝ) ≤ (k : ℝ) + 1 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hN1)]
        have hrm : r < N := Nat.mod_lt n hN1
        have hnat : n ≤ (k + 1) * N := by nlinarith
        exact_mod_cast hnat
      have hsub : (n : ℝ) / (N : ℝ) - 2 ≤ ((k - 1 : ℕ) : ℝ) := by
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; norm_num
        linarith
      calc Λ' ^ (k - 1)
          = Λ' ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast Λ' (k - 1)).symm
        _ ≤ Λ' ^ ((n : ℝ) / (N : ℝ) - 2) :=
            Real.rpow_le_rpow_of_exponent_ge hΛ'0 hΛ'1.le hsub
        _ = Λ' ^ ((n : ℝ) / (N : ℝ)) * Λ' ^ (-2 : ℝ) := by
            rw [sub_eq_add_neg, Real.rpow_add hΛ'0]
        _ = (Λ'⁻¹) ^ 2 * θ₀ ^ n := by
            rw [hθn, Real.rpow_neg hΛ'0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, inv_pow, mul_comm]
    dsimp [C₀]
    calc Λ' ^ (k - 1) * D ≤ ((Λ'⁻¹) ^ 2 * θ₀ ^ n) * D :=
          mul_le_mul_of_nonneg_right hpow_le hD_pos.le
      _ = (Λ'⁻¹) ^ 2 * D * θ₀ ^ n := by ring
  exact coneClose_mono (posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hf n).1.2 hbound hc1

/-! ### Eigenfunction, Leading Eigenvalue, and Hölder Spectral Gap -/

private lemma sftBranchTransferOp_iterate_holder_bound [Fintype ι] {T : ι → ι → Prop}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {g : OneSidedMarkovSpace T → ℝ} (hg : IsOneSidedHolder ρ g) :
    ∀ n : ℕ, IsOneSidedHolder ρ ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[n] g) ∧
      oneSidedHolderNorm ρ ((sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[n] g) ≤
        ((Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) *
          (3 + oneSidedHolderSeminorm ρ ψ) + 1) ^ n * oneSidedHolderNorm ρ g := by
  let B := (Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) *
    (3 + oneSidedHolderSeminorm ρ ψ) + 1
  have hB : 0 ≤ B := by
    have := oneSidedHolderSeminorm_nonneg hρ0 ψ; dsimp [B]; positivity
  intro n
  induction n with
  | zero => simpa using hg
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    obtain ⟨h1, h2⟩ := isOneSidedHolder_sftBranchTransferOp hρ0 hρ1 hψ ih.1
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ih.2 hB)⟩

/-- Under standard Lean axioms, existence of the positive leading eigenvalue, positive
$\rho$-Hölder eigenfunction,
and exponential $\rho$-Hölder spectral gap for the branch transfer operator on a primitive
one-sided Markov shift. -/
theorem exists_ruelle_eigenfunction_and_spectral_gap.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) :
    ∃ (lam : ℝ) (hRaw : OneSidedMarkovSpace T → ℝ) (K₀ C θ : ℝ),
      0 < lam ∧ 0 ≤ K₀ ∧ (∀ x, Real.exp (-K₀) ≤ hRaw x ∧ hRaw x ≤ Real.exp K₀) ∧
      IsOneSidedHolder ρ hRaw ∧
      (∀ x, sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) hRaw x = lam * hRaw x) ∧
      0 ≤ C ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ g : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ g →
        ∃ c : ℝ, ∀ n : ℕ, oneSidedHolderNorm ρ
          (fun x ↦ lam⁻¹ ^ n * (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[n] g x -
            c * hRaw x) ≤ C * θ ^ n * oneSidedHolderNorm ρ g := by
  let L := sftBranchTransferOp T (fun y ↦ Real.exp (ψ y))
  have hL_smul : ∀ c φ x, L (c • φ) x = c * L φ x := sftBranchTransferOp_smul T _
  have hL_mono : ∀ {φ₁ φ₂}, (∀ y, φ₁ y ≤ φ₂ y) → ∀ x, L φ₁ x ≤ L φ₂ x :=
    sftBranchTransferOp_mono (fun _ ↦ (Real.exp_pos _).le)
  have hL_iter_smul : ∀ c φ n x, L^[n] (c • φ) x = c * L^[n] φ x :=
    sftBranchTransferOp_iterate_smul T _
  have hL_iter_mono : ∀ {φ₁ φ₂}, (∀ y, φ₁ y ≤ φ₂ y) → ∀ n x, L^[n] φ₁ x ≤ L^[n] φ₂ x :=
    sftBranchTransferOp_iterate_mono (fun _ ↦ (Real.exp_pos _).le)
  let a := coneParam ρ ψ
  have ha : 0 < a := coneParam_pos hρ0 hρ1 ψ
  obtain ⟨N, K₀, C₀, θ₀, hN1, hK₀, hC₀, hθ₀, hrat, hcc⟩ :=
    exists_cone_contraction hprim hρ0 hρ1 hψ
  obtain ⟨x₀⟩ := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  have : Nonempty (OneSidedMarkovSpace T) := ⟨x₀⟩
  let oneFn : OneSidedMarkovSpace T → ℝ := fun _ ↦ 1
  have hone : PosConeMem T ρ a oneFn := posConeMem_const T hρ0 ha.le one_pos
  have hL1_pos : ∀ n, PosConeMem T ρ a (L^[n] oneFn) := fun n ↦
    (posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hone n).1
  let hSeq : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦ L^[n] oneFn x / L^[n] oneFn x₀
  have hhSeq_smul : ∀ n, hSeq n = (L^[n] oneFn x₀)⁻¹ • L^[n] oneFn := fun n ↦
    funext fun x ↦ by simp [hSeq, div_eq_inv_mul]
  have hhSeq_pos : ∀ n, PosConeMem T ρ a (hSeq n) := fun n ↦ by
    rw [hhSeq_smul n]; exact posConeMem_smul (inv_pos.mpr ((hL1_pos n).1 x₀)) (hL1_pos n)
  have hhSeq_x₀ : ∀ n, hSeq n x₀ = 1 := fun n ↦ div_self ((hL1_pos n).1 x₀).ne'
  have hhSeq_rat : ∀ n, N ≤ n → ∀ x y, hSeq n x ≤ Real.exp K₀ * hSeq n y := fun n hn x y ↦ by
    have hsplit : L^[n] oneFn = L^[N] (L^[n - N] oneFn) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hn]
    have h1 : L^[n] oneFn x ≤ Real.exp K₀ * L^[n] oneFn y := by
      rw [hsplit]; exact hrat _ (hL1_pos (n - N)) x y
    dsimp [hSeq]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 ((hL1_pos n).1 x₀).le
  have hhSeq_bounds : ∀ n, N ≤ n → ∀ x, Real.exp (-K₀) ≤ hSeq n x ∧ hSeq n x ≤ Real.exp K₀ :=
    fun n hn x ↦ by
      refine ⟨?_, ?_⟩
      · have h1 : 1 ≤ Real.exp K₀ * hSeq n x := by simpa [hhSeq_x₀ n] using hhSeq_rat n hn x₀ x
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-K₀)).le
        rwa [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
      · simpa [hhSeq_x₀ n] using hhSeq_rat n hn x x₀
  have hhSeq_cauchy_bound : ∀ {n m}, N ≤ n → n ≤ m → ∀ x,
      |hSeq m x - hSeq n x| ≤ (Real.exp (C₀ * θ₀ ^ n) - 1) * Real.exp K₀ := by
    intro n m hn hnm x
    have hsplit : L^[m] oneFn = L^[n] (L^[m - n] oneFn) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hnm]
    have hclose1 : ConeClose T ρ a (L^[n] oneFn) (L^[m] oneFn) (C₀ * θ₀ ^ n) := by
      rw [hsplit]; exact hcc n hn oneFn (L^[m - n] oneFn) hone (hL1_pos (m - n))
    have hclose2 : ConeClose T ρ a (hSeq n) (hSeq m) (C₀ * θ₀ ^ n) := by
      rw [hhSeq_smul n, hhSeq_smul m]
      exact coneClose_smul (inv_pos.mpr ((hL1_pos n).1 x₀))
        (inv_pos.mpr ((hL1_pos m).1 x₀)) hclose1
    obtain ⟨hd, α, hα, hlo, hhi⟩ := hclose2
    have hα1 : α ≤ 1 := by simpa [hhSeq_x₀] using coneLE_pointwise hlo x₀
    have hβ1 : 1 ≤ Real.exp (C₀ * θ₀ ^ n) * α := by
      simpa [hhSeq_x₀] using coneLE_pointwise hhi x₀
    have hpt := (oneSidedHolderNorm_sub_le_of_coneLE hprim.isIrreducible hρ0 hρ1 ha.le hd
      (hhSeq_pos n) hα hα1 hβ1 hlo hhi).1 x
    exact hpt.trans
      (mul_le_mul_of_nonneg_left (hhSeq_bounds n hn x).2 (by linarith [Real.one_le_exp hd]))
  have hhSeq_cauchy : ∀ x, CauchySeq (fun n ↦ hSeq n x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun n ↦ (Real.exp (C₀ * θ₀ ^ n) - 1) * Real.exp K₀) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ C₀ * θ₀ ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.1.le hθ₀.2).const_mul C₀
      simpa using ((Real.continuous_exp.tendsto 0).comp h0 |>.sub_const 1).mul_const (Real.exp K₀)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨max N M, fun m hm n hn ↦ ?_⟩
    wlog hnm : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
    rw [Real.dist_eq]
    have hle := hhSeq_cauchy_bound ((le_max_left N M).trans hn) hnm x
    have hlt := hM n ((le_max_right N M).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hC₀.le (pow_nonneg hθ₀.1.le n))))
      (Real.exp_pos _).le)] at hlt
    exact hle.trans_lt hlt
  let hRaw : OneSidedMarkovSpace T → ℝ := fun x ↦ limUnder atTop (fun n ↦ hSeq n x)
  have hhRaw_tendsto : ∀ x, Tendsto (fun n ↦ hSeq n x) atTop (𝓝 (hRaw x)) := fun x ↦
    (hhSeq_cauchy x).tendsto_limUnder
  have hhRaw_bounds : ∀ x, Real.exp (-K₀) ≤ hRaw x ∧ hRaw x ≤ Real.exp K₀ := fun x ↦
    ⟨ge_of_tendsto (hhRaw_tendsto x) (eventually_atTop.mpr ⟨N, fun n hn ↦ (hhSeq_bounds n hn x).1⟩),
     le_of_tendsto (hhRaw_tendsto x) (eventually_atTop.mpr ⟨N, fun n hn ↦ (hhSeq_bounds n hn x).2⟩)⟩
  have hhRaw_pos : PosConeMem T ρ a hRaw :=
    ⟨fun x ↦ (Real.exp_pos (-K₀)).trans_le (hhRaw_bounds x).1,
     coneMem_of_tendsto (fun n ↦ (hhSeq_pos n).2) hhRaw_tendsto⟩
  have hhRaw_hol : IsOneSidedHolder ρ hRaw :=
    (coneMem_bddAbove hprim.isIrreducible hρ0 hρ1 ha.le hhRaw_pos.2).1
  have hL_tendsto : ∀ x, Tendsto (fun n ↦ L (hSeq n) x) atTop (𝓝 (L hRaw x)) := fun x ↦ by
    simp only [L, sftBranchTransferOp_def]
    suffices ∀ s : Finset ι,
        Tendsto (fun n ↦ ∑ b ∈ s, branchWeight T (fun y ↦ Real.exp (ψ y)) b x *
            hSeq n (oneSidedInverseBranch T b x))
          atTop (𝓝 (∑ b ∈ s, branchWeight T (fun y ↦ Real.exp (ψ y)) b x *
            hRaw (oneSidedInverseBranch T b x))) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact ((hhRaw_tendsto _).const_mul _).add ih
  let lam : ℝ := L hRaw x₀
  have hlam_pos : 0 < lam := (posConeMem_sftBranchTransferOp hprim hρ0 hρ1 hψ hhRaw_pos).1 x₀
  have hLhRaw : ∀ x, L hRaw x = lam * hRaw x := fun x ↦ by
    have hstep : ∀ n, L (hSeq n) x = L (hSeq n) x₀ * hSeq (n + 1) x := fun n ↦ by
      have hLn : ∀ z, L (hSeq n) z = L^[n + 1] oneFn z / L^[n] oneFn x₀ := fun z ↦ by
        rw [hhSeq_smul n, hL_smul, ← Function.iterate_succ_apply' L n oneFn, div_eq_inv_mul]
      rw [hLn x, hLn x₀]
      dsimp only [hSeq]
      rw [div_mul_div_comm, mul_comm (L^[n + 1] oneFn x₀),
        mul_div_mul_right _ _ ((hL1_pos (n + 1)).1 x₀).ne']
    have hrhs : Tendsto (fun n ↦ L (hSeq n) x₀ * hSeq (n + 1) x) atTop (𝓝 (lam * hRaw x)) :=
      (hL_tendsto x₀).mul ((hhRaw_tendsto x).comp (tendsto_add_atTop_nat 1))
    exact tendsto_nhds_unique (hL_tendsto x) (by simpa only [← hstep] using hrhs)
  have hLhRaw_iter : ∀ n x, L^[n] hRaw x = lam ^ n * hRaw x := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', show L^[k] hRaw = (lam ^ k) • hRaw from funext ih,
        hL_smul, hLhRaw x, pow_succ]; ring
  -- Cone convergence constant
  let C_cone : ℝ :=
    (1 + max 2 (2 * a * Real.exp (a * ρ))) * (C₀ * Real.exp C₀) * Real.exp (2 * K₀)
  have hC_cone_nn : 0 ≤ C_cone := by
    have h1 : (0 : ℝ) ≤ max 2 (2 * a * Real.exp (a * ρ)) := le_trans zero_le_two (le_max_left _ _)
    dsimp [C_cone]; positivity
  have hcone_gap : ∀ f : OneSidedMarkovSpace T → ℝ, PosConeMem T ρ a f →
      ∃ c : ℝ, 0 < c ∧ c ≤ Real.exp K₀ * oneSidedSupNorm f ∧
        ∀ n : ℕ, N ≤ n → oneSidedHolderNorm ρ
          (fun x ↦ lam⁻¹ ^ n * L^[n] f x - c * hRaw x) ≤
            C_cone * θ₀ ^ n * oneSidedSupNorm f := by
    intro f hf
    have hf_hol : IsOneSidedHolder ρ f :=
      (coneMem_bddAbove hprim.isIrreducible hρ0 hρ1 ha.le hf.2).1
    let q : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦ lam⁻¹ ^ n * L^[n] f x / hRaw x
    have hq_pos : ∀ n x, 0 < q n x := fun n x ↦
      div_pos (mul_pos (pow_pos (inv_pos.mpr hlam_pos) n)
        ((posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hf n).1.1 x)) (hhRaw_pos.1 x)
    have hq_le : ∀ n x, q n x ≤ Real.exp K₀ * oneSidedSupNorm f := fun n x ↦ by
      have hf_le : ∀ y, f y ≤ (Real.exp K₀ * oneSidedSupNorm f) * hRaw y := fun y ↦ by
        have h1 : f y ≤ oneSidedSupNorm f :=
          (le_abs_self (f y)).trans (abs_apply_le_oneSidedSupNorm hf_hol y)
        have h2 : 1 ≤ Real.exp K₀ * hRaw y := by
          have hm := mul_le_mul_of_nonneg_left (hhRaw_bounds y).1 (Real.exp_pos K₀).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
        calc f y ≤ oneSidedSupNorm f := h1
          _ = oneSidedSupNorm f * 1 := (mul_one _).symm
          _ ≤ oneSidedSupNorm f * (Real.exp K₀ * hRaw y) :=
              mul_le_mul_of_nonneg_left h2 (oneSidedSupNorm_nonneg f)
          _ = (Real.exp K₀ * oneSidedSupNorm f) * hRaw y := by ring
      have hLn := hL_iter_mono hf_le n x
      rw [show (fun y ↦ (Real.exp K₀ * oneSidedSupNorm f) * hRaw y) =
          (Real.exp K₀ * oneSidedSupNorm f) • hRaw from rfl,
        hL_iter_smul, hLhRaw_iter n x] at hLn
      dsimp [q]
      rw [div_le_iff₀ (hhRaw_pos.1 x)]
      have hmul := mul_le_mul_of_nonneg_left hLn (pow_nonneg (inv_pos.mpr hlam_pos).le n)
      calc lam⁻¹ ^ n * L^[n] f x
          ≤ lam⁻¹ ^ n * (Real.exp K₀ * oneSidedSupNorm f * (lam ^ n * hRaw x)) := hmul
        _ = (lam⁻¹ * lam) ^ n * (Real.exp K₀ * oneSidedSupNorm f * hRaw x) := by
            rw [mul_pow]; ring
        _ = Real.exp K₀ * oneSidedSupNorm f * hRaw x := by
            rw [inv_mul_cancel₀ hlam_pos.ne', one_pow, one_mul]
    have hq_bddB : ∀ n, BddBelow (range (q n)) := fun n ↦
      ⟨0, by rintro _ ⟨x, rfl⟩; exact (hq_pos n x).le⟩
    have hq_bddA : ∀ n, BddAbove (range (q n)) := fun n ↦
      ⟨Real.exp K₀ * oneSidedSupNorm f, by rintro _ ⟨x, rfl⟩; exact hq_le n x⟩
    let aSeq : ℕ → ℝ := fun n ↦ sInf (range (q n))
    let bSeq : ℕ → ℝ := fun n ↦ sSup (range (q n))
    have ha_le_q : ∀ n x, aSeq n ≤ q n x := fun n x ↦ csInf_le (hq_bddB n) ⟨x, rfl⟩
    have hq_le_b : ∀ n x, q n x ≤ bSeq n := fun n x ↦ le_csSup (hq_bddA n) ⟨x, rfl⟩
    have ha_step : ∀ n, aSeq n ≤ aSeq (n + 1) := fun n ↦ by
      refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have h1 : ∀ y, aSeq n * hRaw y ≤ lam⁻¹ ^ n * L^[n] f y := fun y ↦
        (le_div_iff₀ (hhRaw_pos.1 y)).mp (ha_le_q n y)
      have h2 := hL_mono h1 x
      rw [show (fun y ↦ aSeq n * hRaw y) = aSeq n • hRaw from rfl, hL_smul,
        hLhRaw x, show (fun y ↦ lam⁻¹ ^ n * L^[n] f y) = (lam⁻¹ ^ n) • L^[n] f from rfl,
        hL_smul, ← Function.iterate_succ_apply' L n f] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hlam_pos).le
      dsimp [q]
      rw [le_div_iff₀ (hhRaw_pos.1 x), pow_succ']
      calc aSeq n * hRaw x = lam⁻¹ * (aSeq n * (lam * hRaw x)) := by
            field_simp [hlam_pos.ne']
        _ ≤ lam⁻¹ * (lam⁻¹ ^ n * L^[n + 1] f x) := h3
        _ = lam⁻¹ * lam⁻¹ ^ n * L^[n + 1] f x := by ring
    have hb_step : ∀ n, bSeq (n + 1) ≤ bSeq n := fun n ↦ by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have h1 : ∀ y, lam⁻¹ ^ n * L^[n] f y ≤ bSeq n * hRaw y := fun y ↦
        (div_le_iff₀ (hhRaw_pos.1 y)).mp (hq_le_b n y)
      have h2 := hL_mono h1 x
      rw [show (fun y ↦ bSeq n * hRaw y) = bSeq n • hRaw from rfl, hL_smul,
        hLhRaw x, show (fun y ↦ lam⁻¹ ^ n * L^[n] f y) = (lam⁻¹ ^ n) • L^[n] f from rfl,
        hL_smul, ← Function.iterate_succ_apply' L n f] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hlam_pos).le
      dsimp [q]
      rw [div_le_iff₀ (hhRaw_pos.1 x), pow_succ']
      calc lam⁻¹ * lam⁻¹ ^ n * L^[n + 1] f x = lam⁻¹ * (lam⁻¹ ^ n * L^[n + 1] f x) := by ring
        _ ≤ lam⁻¹ * (bSeq n * (lam * hRaw x)) := h3
        _ = bSeq n * hRaw x := by field_simp [hlam_pos.ne']
    have ha_mono : Monotone aSeq := monotone_nat_of_le_succ ha_step
    have hb_anti : Antitone bSeq := antitone_nat_of_succ_le hb_step
    have ha_le_b : ∀ m n, aSeq m ≤ bSeq n := fun m n ↦
      (ha_mono (le_max_left m n)).trans
        (((ha_le_q (max m n) x₀).trans (hq_le_b (max m n) x₀)).trans (hb_anti (le_max_right m n)))
    let c : ℝ := ⨆ n, aSeq n
    have ha_bddA : BddAbove (range aSeq) := ⟨bSeq 0, by rintro _ ⟨m, rfl⟩; exact ha_le_b m 0⟩
    have ha_le_c : ∀ n, aSeq n ≤ c := fun n ↦ le_ciSup ha_bddA n
    have hc_le_b : ∀ n, c ≤ bSeq n := fun n ↦ ciSup_le fun m ↦ ha_le_b m n
    have hc_pos : 0 < c := by
      have haN_pos : 0 < aSeq N := by
        have hloN : 0 < lam⁻¹ ^ N * (Real.exp (-K₀) * L^[N] f x₀) / Real.exp K₀ :=
          div_pos (mul_pos (pow_pos (inv_pos.mpr hlam_pos) N)
            (mul_pos (Real.exp_pos _)
              ((posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hf N).1.1 x₀)))
            (Real.exp_pos _)
        refine hloN.trans_le (le_csInf (range_nonempty _) ?_)
        rintro _ ⟨x, rfl⟩
        have hrx : Real.exp (-K₀) * L^[N] f x₀ ≤ L^[N] f x := by
          have hm := mul_le_mul_of_nonneg_left (hrat f hf x₀ x) (Real.exp_pos (-K₀)).le
          rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
        dsimp [q]
        calc lam⁻¹ ^ N * (Real.exp (-K₀) * L^[N] f x₀) / Real.exp K₀
            ≤ lam⁻¹ ^ N * L^[N] f x / Real.exp K₀ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrx (pow_nonneg (inv_pos.mpr hlam_pos).le N))
                (Real.exp_pos _).le
          _ ≤ lam⁻¹ ^ N * L^[N] f x / hRaw x :=
              div_le_div_of_nonneg_left
                (mul_nonneg (pow_nonneg (inv_pos.mpr hlam_pos).le N)
                  ((posConeMem_sftBranchTransferOp_iterate hprim hρ0 hρ1 hψ hf N).1.1 x).le)
                (hhRaw_pos.1 x) (hhRaw_bounds x).2
      exact haN_pos.trans_le (ha_le_c N)
    have hc_le : c ≤ Real.exp K₀ * oneSidedSupNorm f :=
      (hc_le_b 0).trans (csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hq_le 0 x))
    refine ⟨c, hc_pos, hc_le, fun n hn ↦ ?_⟩
    have hcl1 : ConeClose T ρ a (L^[n] hRaw) (L^[n] f) (C₀ * θ₀ ^ n) :=
      hcc n hn hRaw f hhRaw_pos hf
    have hLh_eq : L^[n] hRaw = (lam ^ n) • hRaw := funext (hLhRaw_iter n)
    rw [hLh_eq] at hcl1
    have hcl2 := coneClose_smul (mul_pos hc_pos (pow_pos (inv_pos.mpr hlam_pos) n))
      (pow_pos (inv_pos.mpr hlam_pos) n) hcl1
    rw [show (c * lam⁻¹ ^ n) • (lam ^ n • hRaw) = c • hRaw from funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      calc c * lam⁻¹ ^ n * (lam ^ n * hRaw x) = c * (lam⁻¹ * lam) ^ n * hRaw x := by
            rw [mul_pow]; ring
        _ = c * hRaw x := by rw [inv_mul_cancel₀ hlam_pos.ne', one_pow, mul_one]] at hcl2
    obtain ⟨hd, α, hα, hlo, hhi⟩ := hcl2
    have hα_le_a : α * c ≤ aSeq n := by
      refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      dsimp [q]
      rw [le_div_iff₀ (hhRaw_pos.1 x)]
      simpa [mul_assoc] using coneLE_pointwise hlo x
    have hb_le_β : bSeq n ≤ Real.exp (C₀ * θ₀ ^ n) * α * c := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      dsimp [q]
      rw [div_le_iff₀ (hhRaw_pos.1 x)]
      simpa [mul_assoc] using coneLE_pointwise hhi x
    have hα1 : α ≤ 1 := by
      have : α * c ≤ 1 * c := by linarith [hα_le_a, ha_le_c n]
      exact le_of_mul_le_mul_right this hc_pos
    have hβ1 : 1 ≤ Real.exp (C₀ * θ₀ ^ n) * α := by
      have : 1 * c ≤ Real.exp (C₀ * θ₀ ^ n) * α * c := by linarith [hc_le_b n, hb_le_β]
      exact le_of_mul_le_mul_right this hc_pos
    have hnorm := (oneSidedHolderNorm_sub_le_of_coneLE hprim.isIrreducible hρ0 hρ1 ha.le hd
      (posConeMem_smul hc_pos hhRaw_pos) hα hα1 hβ1 hlo hhi).2
    have hexp_le : Real.exp (C₀ * θ₀ ^ n) - 1 ≤ C₀ * Real.exp C₀ * θ₀ ^ n := by
      have hpow1 : θ₀ ^ n ≤ 1 := pow_le_one₀ hθ₀.1.le hθ₀.2.le
      calc Real.exp (C₀ * θ₀ ^ n) - 1
          ≤ (C₀ * θ₀ ^ n) * Real.exp (C₀ * θ₀ ^ n) := exp_sub_one_le_mul_exp _
        _ ≤ (C₀ * θ₀ ^ n) * Real.exp C₀ :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
              (mul_nonneg hC₀.le (pow_nonneg hθ₀.1.le n))
        _ = C₀ * Real.exp C₀ * θ₀ ^ n := by ring
    have hsup_ch : oneSidedSupNorm (c • hRaw) ≤ Real.exp (2 * K₀) * oneSidedSupNorm f := by
      rw [oneSidedSupNorm_def]
      refine Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ ?_)
        (mul_nonneg (Real.exp_pos _).le (oneSidedSupNorm_nonneg f))
      dsimp only
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (hhRaw_pos.1 x)]
      have he2 : Real.exp K₀ * Real.exp K₀ = Real.exp (2 * K₀) := by
        rw [← Real.exp_add]; congr 1; ring
      calc c * hRaw x ≤ (Real.exp K₀ * oneSidedSupNorm f) * Real.exp K₀ :=
            mul_le_mul hc_le (hhRaw_bounds x).2 (hhRaw_pos.1 x).le
              (mul_nonneg (Real.exp_pos _).le (oneSidedSupNorm_nonneg f))
        _ = Real.exp (2 * K₀) * oneSidedSupNorm f := by rw [← he2]; ring
    have hcoeff_nn : 0 ≤ 1 + max 2 (2 * a * Real.exp (a * ρ)) := by
      have : (0 : ℝ) ≤ max 2 (2 * a * Real.exp (a * ρ)) := le_trans zero_le_two (le_max_left _ _)
      linarith
    have hmid_nn : 0 ≤ C₀ * Real.exp C₀ * θ₀ ^ n :=
      mul_nonneg (mul_nonneg hC₀.le (Real.exp_pos _).le) (pow_nonneg hθ₀.1.le n)
    calc oneSidedHolderNorm ρ (fun x ↦ lam⁻¹ ^ n * L^[n] f x - c * hRaw x)
        = oneSidedHolderNorm ρ (lam⁻¹ ^ n • L^[n] f - c • hRaw) := rfl
      _ ≤ (1 + max 2 (2 * a * Real.exp (a * ρ))) * (Real.exp (C₀ * θ₀ ^ n) - 1) *
            oneSidedSupNorm (c • hRaw) := hnorm
      _ ≤ (1 + max 2 (2 * a * Real.exp (a * ρ))) * (C₀ * Real.exp C₀ * θ₀ ^ n) *
            (Real.exp (2 * K₀) * oneSidedSupNorm f) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hcoeff_nn) hsup_ch
            (oneSidedSupNorm_nonneg _) (mul_nonneg hcoeff_nn hmid_nn)
      _ = C_cone * θ₀ ^ n * oneSidedSupNorm f := by dsimp [C_cone]; ring
  -- Combine cone tail bound with finite prefix 0 ≤ n < N
  let B_L : ℝ := (Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) *
    (3 + oneSidedHolderSeminorm ρ ψ) + 1
  have hB_L_pos : 0 < B_L := by
    have := oneSidedHolderSeminorm_nonneg hρ0 ψ; dsimp [B_L]; positivity
  let C_tail : ℝ := C_cone * (5 + 2 * a⁻¹)
  let C_head : ℝ :=
    (θ₀⁻¹) ^ N * ((max 1 (lam⁻¹ * B_L)) ^ N +
      Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ hRaw)
  let C : ℝ := max C_tail C_head
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ C_tail := mul_nonneg hC_cone_nn (by positivity)
    exact h1.trans (le_max_left _ _)
  refine ⟨lam, hRaw, K₀, C, θ₀, hlam_pos, hK₀, hhRaw_bounds, hhRaw_hol, hLhRaw, hC_nn, hθ₀, ?_⟩
  intro g hg
  rcases eq_or_lt_of_le (oneSidedHolderNorm_nonneg hρ0 g) with hgn0 | hgn_pos
  · refine ⟨0, fun n ↦ ?_⟩
    have hg0 : g = 0 := funext fun x ↦ by
      have hsup0 : oneSidedSupNorm g ≤ 0 := by
        have h1 := oneSidedHolderSeminorm_nonneg hρ0 g
        rw [oneSidedHolderNorm_def] at hgn0; linarith
      exact abs_nonpos_iff.mp ((abs_apply_le_oneSidedSupNorm hg x).trans hsup0)
    have hzero : (fun x ↦ lam⁻¹ ^ n * L^[n] g x - 0 * hRaw x) = 0 := funext fun x ↦ by
      rw [hg0, sftBranchTransferOp_iterate_zero]; simp
    rw [hzero, oneSidedHolderNorm_zero, ← hgn0, mul_zero]
  · let M : ℝ := (2 + a⁻¹) * oneSidedHolderNorm ρ g
    have hM_pos : 0 < M := mul_pos (by positivity) hgn_pos
    let f₁ : OneSidedMarkovSpace T → ℝ := g + fun _ ↦ M
    let f₂ : OneSidedMarkovSpace T → ℝ := fun _ ↦ M
    have hf₂ : PosConeMem T ρ a f₂ := posConeMem_const T hρ0 ha.le hM_pos
    have hgn_ge_sup : oneSidedSupNorm g ≤ oneSidedHolderNorm ρ g := by
      rw [oneSidedHolderNorm_def]; linarith [oneSidedHolderSeminorm_nonneg hρ0 g]
    have hgn_ge_semi : oneSidedHolderSeminorm ρ g ≤ oneSidedHolderNorm ρ g := by
      rw [oneSidedHolderNorm_def]; linarith [oneSidedSupNorm_nonneg g]
    have hf₁_lo : ∀ x, (1 + a⁻¹) * oneSidedHolderNorm ρ g ≤ f₁ x := fun x ↦ by
      have habs : |g x| ≤ oneSidedHolderNorm ρ g :=
        (abs_apply_le_oneSidedSupNorm hg x).trans hgn_ge_sup
      have hneg := (abs_le.mp habs).1
      change g x + M ≥ (1 + a⁻¹) * oneSidedHolderNorm ρ g
      dsimp [M]; linarith
    have hf₁ : PosConeMem T ρ a f₁ := by
      refine ⟨fun x ↦ (mul_pos (by positivity) hgn_pos).trans_le (hf₁_lo x),
        fun x ↦ (mul_pos (by positivity) hgn_pos).le.trans (hf₁_lo x), fun n hn x y hxy ↦ ?_⟩
      have hdiff : f₁ x - f₁ y ≤ oneSidedHolderNorm ρ g * ρ ^ n := by
        have h1 : f₁ x - f₁ y = g x - g y := by change g x + M - (g y + M) = g x - g y; ring
        rw [h1]
        exact ((le_abs_self _).trans (abs_sub_le_oneSidedHolderSeminorm_mul_pow hg hxy)).trans
          (mul_le_mul_of_nonneg_right hgn_ge_semi (pow_nonneg hρ0.le n))
      have hap : 0 ≤ a * ρ ^ n := mul_nonneg ha.le (pow_nonneg hρ0.le n)
      have hexp : a * ρ ^ n ≤ Real.exp (a * ρ ^ n) - 1 := by
        linarith [Real.add_one_le_exp (a * ρ ^ n)]
      have hfy_ge : a⁻¹ * oneSidedHolderNorm ρ g ≤ f₁ y := by
        linarith [hf₁_lo y]
      have hrhs : oneSidedHolderNorm ρ g * ρ ^ n ≤ (Real.exp (a * ρ ^ n) - 1) * f₁ y := by
        calc oneSidedHolderNorm ρ g * ρ ^ n
            = (a * ρ ^ n) * (a⁻¹ * oneSidedHolderNorm ρ g) := by
              field_simp [ha.ne']
          _ ≤ (Real.exp (a * ρ ^ n) - 1) * f₁ y :=
              mul_le_mul hexp hfy_ge (by positivity) (hap.trans hexp)
      linarith
    have hf₁_sup : oneSidedSupNorm f₁ ≤ (3 + a⁻¹) * oneSidedHolderNorm ρ g := by
      rw [oneSidedSupNorm_def]
      refine Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ ?_) (by positivity)
      dsimp only [f₁]
      rw [Pi.add_apply]
      have habs : |g x| ≤ oneSidedHolderNorm ρ g :=
        (abs_apply_le_oneSidedSupNorm hg x).trans hgn_ge_sup
      have htri : |g x + M| ≤ |g x| + |M| := abs_add_le _ _
      rw [abs_of_pos hM_pos] at htri
      dsimp [M] at htri; linarith
    have hf₂_sup : oneSidedSupNorm f₂ ≤ (2 + a⁻¹) * oneSidedHolderNorm ρ g := by
      rw [oneSidedSupNorm_def]
      refine Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ ?_) (by positivity)
      dsimp only [f₂]
      rw [abs_of_pos hM_pos]
    obtain ⟨c₁, hc₁_pos, hc₁_le, hgap₁⟩ := hcone_gap f₁ hf₁
    obtain ⟨c₂, hc₂_pos, hc₂_le, hgap₂⟩ := hcone_gap f₂ hf₂
    refine ⟨c₁ - c₂, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hg_eq : g = f₁ - f₂ := funext fun x ↦ by
        change g x = (g x + M) - M; ring
      have hdecomp : (fun x ↦ lam⁻¹ ^ n * L^[n] g x - (c₁ - c₂) * hRaw x) =
          (fun x ↦ lam⁻¹ ^ n * L^[n] f₁ x - c₁ * hRaw x) -
            (fun x ↦ lam⁻¹ ^ n * L^[n] f₂ x - c₂ * hRaw x) := funext fun x ↦ by
        simp only [Pi.sub_apply]
        rw [hg_eq, sftBranchTransferOp_iterate_sub]; ring
      have hhol₁ : IsOneSidedHolder ρ (fun x ↦ lam⁻¹ ^ n * L^[n] f₁ x - c₁ * hRaw x) :=
        (((sftBranchTransferOp_iterate_holder_bound hρ0 hρ1 hψ
          (coneMem_bddAbove hprim.isIrreducible hρ0 hρ1 ha.le hf₁.2).1 n).1).smul _).sub
          (hhRaw_hol.smul _)
      have hhol₂ : IsOneSidedHolder ρ (fun x ↦ lam⁻¹ ^ n * L^[n] f₂ x - c₂ * hRaw x) :=
        (((sftBranchTransferOp_iterate_holder_bound hρ0 hρ1 hψ
          (coneMem_bddAbove hprim.isIrreducible hρ0 hρ1 ha.le hf₂.2).1 n).1).smul _).sub
          (hhRaw_hol.smul _)
      have hCθ_nn : 0 ≤ C_cone * θ₀ ^ n := mul_nonneg hC_cone_nn (pow_nonneg hθ₀.1.le n)
      rw [hdecomp]
      calc oneSidedHolderNorm ρ
            ((fun x ↦ lam⁻¹ ^ n * L^[n] f₁ x - c₁ * hRaw x) -
              (fun x ↦ lam⁻¹ ^ n * L^[n] f₂ x - c₂ * hRaw x))
          ≤ oneSidedHolderNorm ρ (fun x ↦ lam⁻¹ ^ n * L^[n] f₁ x - c₁ * hRaw x) +
              oneSidedHolderNorm ρ (fun x ↦ lam⁻¹ ^ n * L^[n] f₂ x - c₂ * hRaw x) :=
            oneSidedHolderNorm_sub_le hhol₁ hhol₂
        _ ≤ C_cone * θ₀ ^ n * oneSidedSupNorm f₁ + C_cone * θ₀ ^ n * oneSidedSupNorm f₂ :=
            add_le_add (hgap₁ n hn) (hgap₂ n hn)
        _ ≤ C_cone * θ₀ ^ n * ((3 + a⁻¹) * oneSidedHolderNorm ρ g) +
              C_cone * θ₀ ^ n * ((2 + a⁻¹) * oneSidedHolderNorm ρ g) :=
            add_le_add (mul_le_mul_of_nonneg_left hf₁_sup hCθ_nn)
              (mul_le_mul_of_nonneg_left hf₂_sup hCθ_nn)
        _ = C_tail * θ₀ ^ n * oneSidedHolderNorm ρ g := by dsimp [C_tail]; ring
        _ ≤ C * θ₀ ^ n * oneSidedHolderNorm ρ g :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ₀.1.le n)) hgn_pos.le
    · have hnlt : n ≤ N := le_of_not_ge hn
      obtain ⟨hLng_hol, hLng_norm⟩ := sftBranchTransferOp_iterate_holder_bound hρ0 hρ1 hψ hg n
      have hterm1 : oneSidedHolderNorm ρ (lam⁻¹ ^ n • L^[n] g) ≤
          (max 1 (lam⁻¹ * B_L)) ^ N * oneSidedHolderNorm ρ g := by
        calc oneSidedHolderNorm ρ (lam⁻¹ ^ n • L^[n] g)
            ≤ |lam⁻¹ ^ n| * oneSidedHolderNorm ρ (L^[n] g) :=
              oneSidedHolderNorm_smul_le _ hLng_hol
          _ = lam⁻¹ ^ n * oneSidedHolderNorm ρ (L^[n] g) := by
              rw [abs_of_pos (pow_pos (inv_pos.mpr hlam_pos) n)]
          _ ≤ lam⁻¹ ^ n * (B_L ^ n * oneSidedHolderNorm ρ g) :=
              mul_le_mul_of_nonneg_left hLng_norm (pow_nonneg (inv_pos.mpr hlam_pos).le n)
          _ = (lam⁻¹ * B_L) ^ n * oneSidedHolderNorm ρ g := by rw [mul_pow]; ring
          _ ≤ (max 1 (lam⁻¹ * B_L)) ^ n * oneSidedHolderNorm ρ g :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
                hgn_pos.le
          _ ≤ (max 1 (lam⁻¹ * B_L)) ^ N * oneSidedHolderNorm ρ g :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) hnlt) hgn_pos.le
      have hc_abs : |c₁ - c₂| ≤ Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ g := by
        have h1 : |c₁ - c₂| ≤ c₁ + c₂ := by
          rw [abs_le]; constructor <;> linarith [hc₁_pos, hc₂_pos]
        have h2 : c₁ ≤ Real.exp K₀ * ((3 + a⁻¹) * oneSidedHolderNorm ρ g) :=
          hc₁_le.trans (mul_le_mul_of_nonneg_left hf₁_sup (Real.exp_pos _).le)
        have h3 : c₂ ≤ Real.exp K₀ * ((2 + a⁻¹) * oneSidedHolderNorm ρ g) :=
          hc₂_le.trans (mul_le_mul_of_nonneg_left hf₂_sup (Real.exp_pos _).le)
        linarith
      have hterm2 : oneSidedHolderNorm ρ ((c₁ - c₂) • hRaw) ≤
          Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ hRaw * oneSidedHolderNorm ρ g := by
        calc oneSidedHolderNorm ρ ((c₁ - c₂) • hRaw)
            ≤ |c₁ - c₂| * oneSidedHolderNorm ρ hRaw := oneSidedHolderNorm_smul_le _ hhRaw_hol
          _ ≤ (Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ g) *
                oneSidedHolderNorm ρ hRaw :=
              mul_le_mul_of_nonneg_right hc_abs (oneSidedHolderNorm_nonneg hρ0 hRaw)
          _ = Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ hRaw *
                oneSidedHolderNorm ρ g := by ring
      have hθ_ge : 1 ≤ (θ₀⁻¹) ^ N * θ₀ ^ n := by
        have h1 : θ₀ ^ N ≤ θ₀ ^ n := pow_le_pow_of_le_one hθ₀.1.le hθ₀.2.le hnlt
        have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_pos.mpr hθ₀.1).le N)
        rwa [← mul_pow, inv_mul_cancel₀ hθ₀.1.ne', one_pow] at h2
      have hbase_nn : 0 ≤ (max 1 (lam⁻¹ * B_L)) ^ N +
          Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ hRaw := by
        have h1 : (0 : ℝ) ≤ max 1 (lam⁻¹ * B_L) := zero_le_one.trans (le_max_left _ _)
        have h2 := oneSidedHolderNorm_nonneg hρ0 hRaw
        positivity
      calc oneSidedHolderNorm ρ (fun x ↦ lam⁻¹ ^ n * L^[n] g x - (c₁ - c₂) * hRaw x)
          = oneSidedHolderNorm ρ (lam⁻¹ ^ n • L^[n] g - (c₁ - c₂) • hRaw) := rfl
        _ ≤ oneSidedHolderNorm ρ (lam⁻¹ ^ n • L^[n] g) +
              oneSidedHolderNorm ρ ((c₁ - c₂) • hRaw) :=
            oneSidedHolderNorm_sub_le (hLng_hol.smul _) (hhRaw_hol.smul _)
        _ ≤ ((max 1 (lam⁻¹ * B_L)) ^ N +
              Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ hRaw) *
              oneSidedHolderNorm ρ g := by linarith
        _ = 1 * (((max 1 (lam⁻¹ * B_L)) ^ N +
              Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ hRaw) *
              oneSidedHolderNorm ρ g) := (one_mul _).symm
        _ ≤ ((θ₀⁻¹) ^ N * θ₀ ^ n) * (((max 1 (lam⁻¹ * B_L)) ^ N +
              Real.exp K₀ * (5 + 2 * a⁻¹) * oneSidedHolderNorm ρ hRaw) *
              oneSidedHolderNorm ρ g) :=
            mul_le_mul_of_nonneg_right hθ_ge (mul_nonneg hbase_nn hgn_pos.le)
        _ = C_head * θ₀ ^ n * oneSidedHolderNorm ρ g := by dsimp [C_head]; ring
        _ ≤ C * θ₀ ^ n * oneSidedHolderNorm ρ g :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ₀.1.le n)) hgn_pos.le

end BirkhoffCone

end Dynamics
