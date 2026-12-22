module

public import PaperLib.Computability.ComputableAnalysis.Continuity
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

import Mathlib.Computability.Reduce
import Mathlib.Data.List.GetD
import TauCeti.Computability.RE

/-!
# Admissible Cauchy Reals versus Naive Decimal Expansions

This module develops the admissible Cauchy representation $\rho_C$ of $\mathbb{R}$ and contrasts it
with the unsigned naive base-$10$ decimal representation $\rho_{10}$ on $[0, \infty)$:

- Rapid rational Cauchy streams `IsRapidCauchyRat` under $\nu_{\mathbb{Q}} =
  \mathrm{Denumerable.ofNat}\,\mathbb{Q}$, the Cauchy representation `cauchyRepReal` of
  $\mathbb{R}$, its subspace restriction `cauchyRepIci` to $[0, \infty)$, modulus bridges, the
  uniform rational approximation characterization `isComputableMap_nat_cauchyRepReal_iff` of
  computable real sequences, and positive and negative computable-point witnesses.
- Computability of rational inclusion, negation, addition, subtraction, multiplication, and scalar
  multiplication on `cauchyRepReal` and `cauchyRepIci`, together with `computableRealSubring`.
- Unsigned decimal streams `IsDecimalStream`, series evaluation `decimalStreamEval` with explicit
  `Summable` guards and surjectivity onto $[0, \infty)$, `decimalRepIci`, the two-name
  characterization of $1$, computability of $\mathrm{id}_{[0,\infty)}$ from `decimalRepIci` to
  `cauchyRepIci`, Turing's discontinuity theorem for $x \mapsto 3x$ on `decimalRepIci`, and
  non-equivalence of `decimalRepIci` and `cauchyRepIci`.

## Main declarations

- `Computability.IsRapidCauchyRat`, `Computability.cauchyRepReal`, `Computability.cauchyRepIci`,
  `Computability.abs_sub_ofNat_le_of_mem_cauchyRepReal`,
  `Computability.mem_cauchyRepReal_of_abs_sub_le`,
  `Computability.isComputableMap_nat_cauchyRepReal_iff`.
- `Computability.isComputableMap_ratCast`, `Computability.isComputablePoint_cauchyRepReal_rat`,
  `Computability.exists_not_isComputablePoint_cauchyRepReal`,
  `Computability.isComputableMap_realNeg`, `Computability.isComputableMap_realAdd`,
  `Computability.isComputableMap_realSub`, `Computability.isComputableMap_realMul`,
  `Computability.computableRealSubring`, `Computability.isComputableMap_constMul`,
  `Computability.isComputableMap_constMul_cauchyRepIci`, `Computability.mulThreeIci`,
  `Computability.isComputableMap_mulThree_cauchyRepIci`.
- `Computability.IsDecimalStream`, `Computability.decimalStreamEval`,
  `Computability.IsDecimalStream.summable_decimalDigits`, `Computability.decimalRepIci`,
  `Computability.IsDecimalStream.decimalStreamEval_eq_one_iff`,
  `Computability.isComputableMap_id_decimalRepIci_cauchyRepIci`,
  `Computability.not_exists_continuous_subspace_decimal_mulThree`,
  `Computability.not_isContinuousMap_mulThree_decimalRepIci`,
  `Computability.not_isComputableMap_mulThree_decimalRepIci`,
  `Computability.not_isContinuousMap_id_cauchyRepIci_decimalRepIci`,
  `Computability.not_equiv_decimalRepIci_cauchyRepIci`,
  `Computability.not_computablyEquiv_decimalRepIci_cauchyRepIci`.
-/

public section

open scoped Topology

namespace Computability

open Weihrauch

/-! ### Dyadic power bounds and Cauchy representation of $\mathbb{R}$ -/

section CauchyRepresentation

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private abbrev encodeInt (z : ℤ) : ℕ := @Encodable.encode ℤ Primcodable.toEncodable z

private lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private lemma ofNat_encodeInt (z : ℤ) : Denumerable.ofNat ℤ (encodeInt z) = z :=
  Denumerable.ofNat_encode z

/-- A stream $p : \mathbb{N} \to \mathbb{N}$ encodes a rapid rational Cauchy sequence with modulus
$2^{-m}$ under $\nu_{\mathbb{Q}} = \mathrm{Denumerable.ofNat}\,\mathbb{Q}$ if
$|\nu_{\mathbb{Q}}(p(m)) - \nu_{\mathbb{Q}}(p(n))| \le 2^{-m}$ for all $m \le n$. -/
def IsRapidCauchyRat (p : ℕ → ℕ) : Prop :=
  ∀ ⦃m n : ℕ⦄, m ≤ n →
    |(Denumerable.ofNat ℚ (p m) : ℝ) - (Denumerable.ofNat ℚ (p n) : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ))

/-- Definitional equality for `IsRapidCauchyRat`. -/
theorem isRapidCauchyRat_def (p : ℕ → ℕ) :
    IsRapidCauchyRat p = ∀ ⦃m n : ℕ⦄, m ≤ n →
      |(Denumerable.ofNat ℚ (p m) : ℝ) - (Denumerable.ofNat ℚ (p n) : ℝ)| ≤
        (2 : ℝ) ^ (-(m : ℤ)) := by rfl

/-- Unfolding equivalence for `IsRapidCauchyRat`. -/
@[simp, grind =] theorem isRapidCauchyRat_iff {p : ℕ → ℕ} :
    IsRapidCauchyRat p ↔ ∀ ⦃m n : ℕ⦄, m ≤ n →
      |(Denumerable.ofNat ℚ (p m) : ℝ) - (Denumerable.ofNat ℚ (p n) : ℝ)| ≤
        (2 : ℝ) ^ (-(m : ℤ)) := Iff.rfl

/-- Positive non-vacuity witness: constant streams satisfy `IsRapidCauchyRat`. -/
theorem exists_isRapidCauchyRat : ∃ p : ℕ → ℕ, IsRapidCauchyRat p :=
  ⟨fun _ ↦ 0, fun _ _ _ ↦ by simp⟩

/-- Negative non-tautology witness: there exists a stream violating `IsRapidCauchyRat`. -/
theorem exists_not_isRapidCauchyRat : ∃ p : ℕ → ℕ, ¬ IsRapidCauchyRat p := by
  let p : ℕ → ℕ := fun m ↦ if m = 0 then encodeRat 0 else encodeRat 2
  refine ⟨p, fun hp ↦ ?_⟩
  have h01 := hp (Nat.zero_le 1)
  simp only [p, ↓reduceIte, Nat.one_ne_zero, ofNat_encodeRat] at h01; norm_num at h01

/-- Every rapid rational Cauchy stream $p$ decodes to a Cauchy sequence in $\mathbb{R}$. -/
theorem IsRapidCauchyRat.cauchySeq {p : ℕ → ℕ} (hp : IsRapidCauchyRat p) :
    CauchySeq fun m ↦ (Denumerable.ofNat ℚ (p m) : ℝ) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have htend : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  rcases le_total m n with hmn | hnm
  · exact (hp hmn).trans_lt ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)
  · rw [abs_sub_comm]
    exact (hp hnm).trans_lt ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)

private lemma isRapidCauchyRat_and_tendsto_of_abs_sub_le {p : ℕ → ℕ} {x : ℝ}
    (h : ∀ m : ℕ, |x - (Denumerable.ofNat ℚ (p m) : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsRapidCauchyRat p ∧
      Filter.Tendsto (fun m ↦ (Denumerable.ofNat ℚ (p m) : ℝ)) Filter.atTop (𝓝 x) := by
  refine ⟨fun m n hmn ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · have hexp : -((n : ℤ) + 1) ≤ -((m : ℤ) + 1) := by omega
    have hn := (h n).trans (zpow_le_zpow_right₀ (by norm_num) hexp)
    have htri : |(Denumerable.ofNat ℚ (p m) : ℝ) - (Denumerable.ofNat ℚ (p n) : ℝ)| ≤
        |x - (Denumerable.ofNat ℚ (p m) : ℝ)| + |x - (Denumerable.ofNat ℚ (p n) : ℝ)| := by
      have heq : (Denumerable.ofNat ℚ (p m) : ℝ) - (Denumerable.ofNat ℚ (p n) : ℝ) =
          (x - (Denumerable.ofNat ℚ (p n) : ℝ)) - (x - (Denumerable.ofNat ℚ (p m) : ℝ)) := by ring
      rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
    refine htri.trans ((add_le_add (h m) hn).trans_eq ?_)
    rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by omega,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  · have htend : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (𝓝 0) := by
      simpa only [zpow_neg, zpow_natCast, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
    obtain ⟨N, hN⟩ := ((htend.eventually (gt_mem_nhds hε)).and
      (Filter.eventually_ge_atTop 0)).exists
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (h m).trans_lt ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN.1)

/-- The admissible Cauchy representation $\rho_C$ of $\mathbb{R}$, with domain `IsRapidCauchyRat`
and value $\lim_{m \to \infty} \nu_{\mathbb{Q}}(p(m))$. -/
noncomputable def cauchyRepReal : Representation ℝ where
  toPFun p := ⟨IsRapidCauchyRat p,
    fun hp ↦ Classical.choose (cauchySeq_tendsto_of_complete hp.cauchySeq)⟩
  surjective x := by
    classical
    have hex : ∀ m : ℕ, ∃ q : ℚ, |x - (q : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := fun m ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((m : ℤ) + 1)) := zpow_pos (by positivity) _
      obtain ⟨q, hq₁, hq₂⟩ :=
        exists_rat_btwn (show x < x + (2 : ℝ) ^ (-((m : ℤ) + 1)) by linarith)
      exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hex
    let p : ℕ → ℕ := fun m ↦ encodeRat (q m)
    have hp : ∀ m : ℕ, |x - (Denumerable.ofNat ℚ (p m) : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
      intro m; rw [show Denumerable.ofNat ℚ (p m) = q m from ofNat_encodeRat (q m)]; exact hq m
    obtain ⟨hcau, htend⟩ := isRapidCauchyRat_and_tendsto_of_abs_sub_le hp
    exact ⟨p, hcau, tendsto_nhds_unique
      (Classical.choose_spec (cauchySeq_tendsto_of_complete hcau.cauchySeq)) htend⟩

/-- Definitional evaluation formula for `cauchyRepReal`. -/
theorem cauchyRepReal_apply_def (p : ℕ → ℕ) :
    cauchyRepReal p = ⟨IsRapidCauchyRat p,
      fun hp ↦ Classical.choose (cauchySeq_tendsto_of_complete hp.cauchySeq)⟩ := by rfl

/-- Domain characterization for `cauchyRepReal`. -/
@[simp, grind =] theorem dom_cauchyRepReal_iff {p : ℕ → ℕ} :
    (cauchyRepReal p).Dom ↔ IsRapidCauchyRat p := Iff.rfl

/-- A stream $p$ is a `cauchyRepReal`-name of $x \in \mathbb{R}$ iff $p$ is a rapid rational
Cauchy stream whose rational decodings converge to $x$. -/
@[simp, grind =]
theorem mem_cauchyRepReal_iff {p : ℕ → ℕ} {x : ℝ} :
    x ∈ cauchyRepReal p ↔ IsRapidCauchyRat p ∧
      Filter.Tendsto (fun m ↦ (Denumerable.ofNat ℚ (p m) : ℝ)) Filter.atTop (𝓝 x) := by
  rw [cauchyRepReal_apply_def, Part.mem_mk_iff]
  exact ⟨fun ⟨hp, hx⟩ ↦ ⟨hp, hx ▸ Classical.choose_spec
      (cauchySeq_tendsto_of_complete hp.cauchySeq)⟩,
    fun ⟨hp, htend⟩ ↦ ⟨hp, tendsto_nhds_unique
      (Classical.choose_spec (cauchySeq_tendsto_of_complete hp.cauchySeq)) htend⟩⟩

/-- Error bound for `cauchyRepReal`-names: if $x \in \rho_C(p)$, then
$|x - \nu_{\mathbb{Q}}(p(m))| \le 2^{-m}$ for every $m \in \mathbb{N}$. -/
theorem abs_sub_ofNat_le_of_mem_cauchyRepReal {p : ℕ → ℕ} {x : ℝ}
    (hx : x ∈ cauchyRepReal p) (m : ℕ) :
    |x - (Denumerable.ofNat ℚ (p m) : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨hp, htend⟩ := mem_cauchyRepReal_iff.mp hx
  have hlim := (tendsto_const_nhds (x := (Denumerable.ofNat ℚ (p m) : ℝ)).sub htend).abs
  rw [abs_sub_comm]; refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hmn using hp hmn

/-- Sufficient modulus criterion for `cauchyRepReal`-names: if
$|x - \nu_{\mathbb{Q}}(p(m))| \le 2^{-(m+1)}$ for all $m \in \mathbb{N}$, then $x \in \rho_C(p)$. -/
theorem mem_cauchyRepReal_of_abs_sub_le {p : ℕ → ℕ} {x : ℝ}
    (h : ∀ m : ℕ, |x - (Denumerable.ofNat ℚ (p m) : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    x ∈ cauchyRepReal p :=
  mem_cauchyRepReal_iff.mpr (isRapidCauchyRat_and_tendsto_of_abs_sub_le h)

/-- Subspace restriction $\rho_C|_{[0, \infty)}$ of `cauchyRepReal` to $[0, \infty)$. -/
noncomputable def cauchyRepIci : Representation (Set.Ici (0 : ℝ)) :=
  cauchyRepReal.subtype (· ∈ Set.Ici (0 : ℝ))

/-- Definitional equality for `cauchyRepIci`. -/
theorem cauchyRepIci_def : cauchyRepIci = cauchyRepReal.subtype (· ∈ Set.Ici (0 : ℝ)) := by rfl

/-- Membership characterization for `cauchyRepIci`. -/
@[simp, grind =] theorem mem_cauchyRepIci_iff {p : ℕ → ℕ} {x : Set.Ici (0 : ℝ)} :
    x ∈ cauchyRepIci p ↔ x.val ∈ cauchyRepReal p := by
  rw [cauchyRepIci_def, Representation.mem_subtype_iff]

/-- A sequence $\mathrm{seq} : \mathbb{N} \to \mathbb{R}$ is
`(Representation.natRep, cauchyRepReal)`-computable iff there exists a binary computable rational
approximation family $\mu : \mathbb{N} \to \mathbb{N} \to \mathbb{Q}$ satisfying
$|\mathrm{seq}(n) - \mu(n, \ell)| \le 2^{-\ell}$ for all $n, \ell \in \mathbb{N}$. -/
theorem isComputableMap_nat_cauchyRepReal_iff {seq : ℕ → ℝ} :
    IsComputableMap Representation.natRep cauchyRepReal (seq : ℕ →. ℝ) ↔
      ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧
        ∀ n ℓ : ℕ, |seq n - (μ n ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  rw [isComputableMap_natRep_iff]
  refine ⟨fun ⟨ψ, hψ, hmem⟩ ↦ ⟨fun n ℓ ↦ Denumerable.ofNat ℚ (ψ n ℓ),
      ((Computable.ofNat ℚ).comp hψ).to₂,
      fun n ℓ ↦ abs_sub_ofNat_le_of_mem_cauchyRepReal (hmem n) ℓ⟩,
    fun ⟨μ, hμ, hbnd⟩ ↦ ?_⟩
  have hψ : Computable₂ (fun n m : ℕ ↦ encodeRat (μ n (m + 1))) := Computable₂.mk
    (Computable.encode.comp (hμ.comp Computable.fst (Computable.succ.comp Computable.snd)))
  refine ⟨fun n m ↦ encodeRat (μ n (m + 1)), hψ,
    fun n ↦ mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
  rw [ofNat_encodeRat]; simpa [Nat.cast_add, Nat.cast_one] using hbnd n (m + 1)

end CauchyRepresentation

/-! ### Computability of real ring operations and the computable real subring -/

section RingOperations

private lemma isComputableMap_cauchyRepReal_of_req_val {X : Type*} {δX : Representation X}
    {f : X → ℝ} {req : List ℕ → ℕ → ℕ} {val : List ℕ → ℕ → ℚ} {R : (ℕ → ℕ) → ℕ → ℚ}
    (hreq_comp : Computable₂ req) (hval_comp : Computable₂ val)
    (hreq_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄, u <+: v → req u m ≤ u.length → req v m = req u m)
    (hval_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄, u <+: v → req u m ≤ u.length → val v m = val u m)
    (heval : ∀ (p : ℕ → ℕ) (m : ℕ), ∃ n : ℕ, req (prefixWord p n) m ≤ n ∧
      val (prefixWord p n) m = R p m)
    (herr : ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ δX p → ∀ m : ℕ,
      |f x - (R p m : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsComputableMap δX cauchyRepReal (f : X →. ℝ) := by
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) := fun p m ↦ encodeRat (R p m)
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (Φ p)) :=
    IsType2Computable.of_req_out (out := fun w m ↦ encodeRat (val w m)) hreq_comp
      (Computable.encode.comp hval_comp).to₂ hreq_pref
      (fun _ _ _ huv hle ↦ congrArg encodeRat (hval_pref huv hle))
      (fun p m ↦ let ⟨n, hle, hv⟩ := heval p m; ⟨n, hle, congrArg encodeRat hv⟩)
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (Φ p), hF,
    isRealizer_lift_iff.mpr fun p x hxp ↦ ⟨Φ p, Part.mem_some _, ?_⟩⟩
  refine mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
  rw [show Denumerable.ofNat ℚ (Φ p m) = R p m from ofNat_encodeRat (R p m)]; exact herr hxp m

private lemma isComputableMap_subtype_lift_iff {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {P : Y → Prop} {f : X → {y : Y // P y}} :
    IsComputableMap δX (δY.subtype P) (f : X →. {y : Y // P y}) ↔
      IsComputableMap δX δY ((fun x ↦ (f x).val) : X →. Y) := by
  refine ⟨fun hf ↦ (isComputableMap_subtypeVal δY P).comp_total hf, fun hf ↦ ?_⟩
  obtain ⟨F, hF, hreal⟩ := isComputableMap_iff.mp hf
  refine isComputableMap_iff.mpr ⟨F, hF, isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
  obtain ⟨q, hqp, hfy⟩ := isRealizer_lift_iff.mp hreal hxp
  exact ⟨q, hqp, Representation.mem_subtype_iff.mpr hfy⟩

/-- The canonical inclusion $\mathbb{Q} \hookrightarrow \mathbb{R}$ is computable from
`Representation.ofDenumerable ℚ` to `cauchyRepReal`. -/
theorem isComputableMap_ratCast :
    IsComputableMap (Representation.ofDenumerable ℚ) cauchyRepReal ((Rat.cast : ℚ → ℝ) : ℚ →. ℝ) :=
  isComputableMap_cauchyRepReal_of_req_val
    (req := fun _ _ ↦ 1) (val := fun w _ ↦ Denumerable.ofNat ℚ (w.getD 0 0))
    (R := fun p _ ↦ Denumerable.ofNat ℚ (p 0)) (Computable.const 1).to₂
    (((Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0)))).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ huv hle ↦ by
      have := huv.length_le
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        huv.getElem (by omega)])
    (fun p _ ↦ ⟨1, le_rfl, by rw [getD_prefixWord p Nat.zero_lt_one 0]⟩)
    (fun _ _ hqp m ↦ by
      rw [Representation.mem_ofDenumerable_iff] at hqp
      rw [hqp, sub_self, abs_zero]; exact zpow_nonneg (by positivity) _)

/-- Every rational number $q \in \mathbb{Q}$ is a computable real under `cauchyRepReal`. -/
theorem isComputablePoint_cauchyRepReal_rat (q : ℚ) :
    cauchyRepReal.IsComputablePoint (q : ℝ) :=
  isComputableMap_ratCast.isComputablePoint_apply
    (Representation.isComputablePoint_ofDenumerable ℚ q)

/-- Positive non-vacuity witness: there exists a `cauchyRepReal`-computable real number. -/
theorem exists_isComputablePoint_cauchyRepReal :
    ∃ x : ℝ, cauchyRepReal.IsComputablePoint x :=
  ⟨0, by simpa using isComputablePoint_cauchyRepReal_rat 0⟩

private lemma computable_rat_floor : Computable (Int.floor : ℚ → ℤ) := by
  have hpred : ComputablePred fun p : ℚ × ℕ ↦
      (Denumerable.ofNat ℤ p.2 : ℚ) ≤ p.1 ∧ p.1 < (Denumerable.ofNat ℤ p.2 : ℚ) + 1 := by
    have hz : Computable fun p : ℚ × ℕ ↦ (Denumerable.ofNat ℤ p.2 : ℚ) :=
      computable_rat_ofInt.comp ((Primrec.ofNat ℤ).to_comp.comp Computable.snd)
    exact (ComputablePred.computable_of_manyOneReducible
        ⟨_, hz.pair Computable.fst, fun _ ↦ Iff.rfl⟩ computablePred_rat_le).and
      (ComputablePred.computable_of_manyOneReducible
        ⟨_, Computable.fst.pair (computable_rat_add.comp hz (Computable.const 1)),
          fun _ ↦ Iff.rfl⟩ computablePred_rat_lt)
  have hex : ∀ q : ℚ, ∃ k : ℕ,
      (Denumerable.ofNat ℤ k : ℚ) ≤ q ∧ q < (Denumerable.ofNat ℤ k : ℚ) + 1 :=
    fun q ↦ ⟨encodeInt ⌊q⌋, by rw [ofNat_encodeInt]; exact ⟨Int.floor_le q, Int.lt_floor_add_one q⟩⟩
  refine ((Primrec.ofNat ℤ).to_comp.comp (Computable.find hpred hex)).of_eq fun q ↦ ?_
  obtain ⟨hle, hlt⟩ := Nat.find_spec (hex q); exact (Int.floor_eq_iff.mpr ⟨hle, hlt⟩).symm

private lemma hasSum_two_div_four_pow :
    HasSum (fun j : ℕ ↦ (2 : ℝ) / (4 : ℝ) ^ (j + 2)) ((1 : ℝ) / 6) := by
  have hgeo :=
    (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by positivity) (by norm_num)).mul_left
      ((2 : ℝ) / 16)
  have heq : (fun j : ℕ ↦ ((2 : ℝ) / 16) * (1 / 4 : ℝ) ^ j) =
      fun j : ℕ ↦ (2 : ℝ) / (4 : ℝ) ^ (j + 2) := by funext j; rw [div_pow, one_pow]; ring
  rwa [heq, show ((2 : ℝ) / 16) * (1 - (1 / 4 : ℝ))⁻¹ = (1 : ℝ) / 6 by norm_num] at hgeo

private lemma four_pow_mul_bitSeries_decomp (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    let c : ℕ → ℝ := fun k ↦ if k ∈ A then 2 else 0
    ∃ M : ℤ, ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 / 6 ∧
      (4 : ℝ) ^ n * (∑' k : ℕ, c k / (4 : ℝ) ^ (k + 1)) = (M : ℝ) + c n / 4 + R := by
  intro c
  have hc0 : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hc2 : ∀ k : ℕ, c k ≤ 2 := fun k ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hdom : Summable fun k : ℕ ↦ (2 : ℝ) / (4 : ℝ) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by positivity) (by norm_num)).mul_left
      ((1 : ℝ) / 2)).congr fun k ↦ by rw [div_pow, one_pow]; ring
  have hsum : Summable fun k : ℕ ↦ c k / (4 : ℝ) ^ (k + 1) :=
    Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hc0 k) (by positivity))
      (fun k ↦ div_le_div_of_nonneg_right (hc2 k) (by positivity)) hdom
  let M : ℤ := ∑ k ∈ Finset.range n, (if k ∈ A then (2 : ℤ) else 0) * (4 : ℤ) ^ (n - 1 - k)
  let R : ℝ := ∑' j : ℕ, c (j + (n + 1)) / (4 : ℝ) ^ (j + 2)
  have hR_sum : Summable fun j : ℕ ↦ c (j + (n + 1)) / (4 : ℝ) ^ (j + 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (hc0 _) (by positivity))
      (fun _ ↦ div_le_div_of_nonneg_right (hc2 _) (by positivity)) hasSum_two_div_four_pow.summable
  refine ⟨M, R, hR_sum.hasSum.nonneg fun _ ↦ div_nonneg (hc0 _) (by positivity),
    (hR_sum.tsum_le_tsum (fun _ ↦ div_le_div_of_nonneg_right (hc2 _) (by positivity))
      hasSum_two_div_four_pow.summable).trans_eq hasSum_two_div_four_pow.tsum_eq, ?_⟩
  have hM_eq : (4 : ℝ) ^ n * (∑ k ∈ Finset.range n, c k / (4 : ℝ) ^ (k + 1)) = (M : ℝ) := by
    rw [Finset.mul_sum]; push_cast [M]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hpow : (4 : ℝ) ^ n = (4 : ℝ) ^ (n - 1 - k) * (4 : ℝ) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [c]; rw [hpow]
    have hne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    split_ifs <;> field_simp
  have htail_eq :
      (4 : ℝ) ^ n * (∑' j : ℕ, c (j + (n + 1)) / (4 : ℝ) ^ (j + (n + 1) + 1)) = R := by
    rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    have hpow : (4 : ℝ) ^ (j + (n + 1) + 1) = (4 : ℝ) ^ n * (4 : ℝ) ^ (j + 2) := by
      rw [← pow_add]; congr 1; omega
    have hne : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [hpow]; field_simp
  have hmid : (4 : ℝ) ^ n * (c n / (4 : ℝ) ^ (n + 1)) = c n / 4 := by
    rw [pow_succ', div_mul_eq_div_div, mul_div_cancel₀ _ (by positivity)]
  rw [← hsum.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ, mul_add, mul_add,
    hM_eq, hmid, htail_eq]

/-- Negative non-tautology witness: there exists a real number that is not a `cauchyRepReal`-
computable point. -/
theorem exists_not_isComputablePoint_cauchyRepReal :
    ∃ x : ℝ, ¬ cauchyRepReal.IsComputablePoint x := by
  classical
  obtain ⟨A, -, hAnot, -⟩ := exists_computable_injective_not_computablePred_range
  let c : ℕ → ℝ := fun k ↦ if k ∈ A then 2 else 0
  let x : ℝ := ∑' k : ℕ, c k / (4 : ℝ) ^ (k + 1)
  refine ⟨x, fun hx ↦ hAnot ?_⟩
  obtain ⟨p, hpcomp, hxp⟩ := Representation.isComputablePoint_iff.mp hx
  let qSeq : ℕ → ℚ := fun n ↦ Denumerable.ofNat ℚ (p (2 * n + 4))
  let sSeq : ℕ → ℚ := fun n ↦ (4 : ℚ) ^ n * qSeq n + 1 / 4
  have hidx : Computable fun n : ℕ ↦ 2 * n + 4 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) (Computable.const 4)
  have hsComp : Computable sSeq :=
    computable_rat_add.comp (computable_rat_mul.comp
      (computable_rat_pow.comp (Computable.const 4) Computable.id)
      ((Computable.ofNat ℚ).comp (hpcomp.comp hidx))) (Computable.const (1 / 4 : ℚ))
  have hdecPred : ComputablePred fun n : ℕ ↦ (⌊sSeq n⌋ : ℚ) + 1 / 2 ≤ sSeq n :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_add.comp (computable_rat_ofInt.comp (computable_rat_floor.comp hsComp))
        (Computable.const (1 / 2 : ℚ))).pair hsComp, fun _ ↦ Iff.rfl⟩ computablePred_rat_le
  refine hdecPred.of_eq fun n ↦ ?_
  obtain ⟨M, R, hR0, hR1, h4nx⟩ := four_pow_mul_bitSeries_decomp A n
  have hq_err := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (2 * n + 4)
  have h4nq_err : |(4 : ℝ) ^ n * x - (4 : ℝ) ^ n * (qSeq n : ℝ)| ≤ 1 / 16 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ ((2 * n : ℕ) : ℤ) := by rw [zpow_natCast, pow_mul]; norm_num
    have hzpow : (4 : ℝ) ^ n * (2 : ℝ) ^ (-((2 * n + 4 : ℕ) : ℤ)) = 1 / 16 := by
      rw [h4, ← zpow_add₀ (by norm_num),
        show ((2 * n : ℕ) : ℤ) + -((2 * n + 4 : ℕ) : ℤ) = -4 by omega]
      norm_num
    exact (mul_le_mul_of_nonneg_left hq_err (by positivity)).trans_eq hzpow
  have hs_cast : (sSeq n : ℝ) = (4 : ℝ) ^ n * (qSeq n : ℝ) + 1 / 4 := by
    dsimp only [sSeq]; push_cast; rfl
  have herr_bounds := abs_le.mp h4nq_err
  by_cases hnA : n ∈ A
  · have hcn : c n = 2 := by simp [c, hnA]
    have hfl : ⌊sSeq n⌋ = M := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast (by linarith : (M : ℝ) ≤ (sSeq n : ℝ)),
        by exact_mod_cast (by linarith : (sSeq n : ℝ) < (M : ℝ) + 1)⟩
    have half_le : (⌊sSeq n⌋ : ℚ) + 1 / 2 ≤ sSeq n := by
      rw [hfl]
      exact_mod_cast (show (((M : ℚ) + 1 / 2 : ℚ) : ℝ) ≤ (sSeq n : ℝ) by push_cast; linarith)
    exact ⟨fun _ ↦ hnA, fun _ ↦ half_le⟩
  · have hcn : c n = 0 := by simp [c, hnA]
    have hfl : ⌊sSeq n⌋ = M := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast (by linarith : (M : ℝ) ≤ (sSeq n : ℝ)),
        by exact_mod_cast (by linarith : (sSeq n : ℝ) < (M : ℝ) + 1)⟩
    have hnot_half : ¬ ((⌊sSeq n⌋ : ℚ) + 1 / 2 ≤ sSeq n) := by
      rw [hfl, not_le]
      exact_mod_cast (show (sSeq n : ℝ) < (((M : ℚ) + 1 / 2 : ℚ) : ℝ) by push_cast; linarith)
    exact ⟨fun h ↦ (hnot_half h).elim, fun h ↦ (hnA h).elim⟩

/-- Real negation $x \mapsto -x$ is `(cauchyRepReal, cauchyRepReal)`-computable. -/
theorem isComputableMap_realNeg :
    IsComputableMap cauchyRepReal cauchyRepReal (((- ·) : ℝ → ℝ) : ℝ →. ℝ) :=
  isComputableMap_cauchyRepReal_of_req_val
    (req := fun _ m ↦ m + 2) (val := fun w m ↦ -Denumerable.ofNat ℚ (w.getD (m + 1) 0))
    (R := fun p m ↦ -Denumerable.ofNat ℚ (p (m + 1)))
    (Computable.succ.comp (Computable.succ.comp Computable.snd)).to₂
    (computable_rat_neg.comp ((Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
        (Computable.succ.comp Computable.snd)))).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ huv hle ↦ by
      have := huv.length_le
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        huv.getElem (by omega)])
    (fun p m ↦ ⟨m + 2, le_rfl, by rw [getD_prefixWord p (by omega) 0]⟩)
    (fun p x hxp m ↦ by
      have hb := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (m + 1)
      have heq : |-x - ((-Denumerable.ofNat ℚ (p (m + 1)) : ℚ) : ℝ)| =
          |x - (Denumerable.ofNat ℚ (p (m + 1)) : ℝ)| := by
        push_cast; rw [← abs_neg]; congr 1; ring
      rw [heq]; simpa [Nat.cast_add, Nat.cast_one] using hb)

/-- Real addition $(x, y) \mapsto x + y$ is
`(cauchyRepReal.prod cauchyRepReal, cauchyRepReal)`-computable. -/
theorem isComputableMap_realAdd :
    IsComputableMap (cauchyRepReal.prod cauchyRepReal) cauchyRepReal
      (((fun xy : ℝ × ℝ ↦ xy.1 + xy.2) : ℝ × ℝ → ℝ) : ℝ × ℝ →. ℝ) := by
  have hidx1 : Computable fun p : List ℕ × ℕ ↦ 2 * (p.2 + 2) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Computable.succ.comp (Computable.succ.comp Computable.snd))
  have hidx2 : Computable fun p : List ℕ × ℕ ↦ 2 * (p.2 + 2) + 1 := Computable.succ.comp hidx1
  have hget1 : Computable fun p : List ℕ × ℕ ↦ Denumerable.ofNat ℚ (p.1.getD (2 * (p.2 + 2)) 0) :=
    (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst hidx1)
  have hget2 : Computable fun p : List ℕ × ℕ ↦
      Denumerable.ofNat ℚ (p.1.getD (2 * (p.2 + 2) + 1) 0) :=
    (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst hidx2)
  refine isComputableMap_cauchyRepReal_of_req_val
    (req := fun _ m ↦ 2 * (m + 2) + 2)
    (val := fun w m ↦ Denumerable.ofNat ℚ (w.getD (2 * (m + 2)) 0) +
      Denumerable.ofNat ℚ (w.getD (2 * (m + 2) + 1) 0))
    (R := fun p m ↦ Denumerable.ofNat ℚ (fstStream p (m + 2)) +
      Denumerable.ofNat ℚ (sndStream p (m + 2)))
    (Computable.succ.comp hidx2).to₂ (computable_rat_add.comp hget1 hget2).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ huv hle ↦ by
      have := huv.length_le
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        huv.getElem (by omega), huv.getElem (by omega)])
    (fun p m ↦ ⟨2 * (m + 2) + 2, le_rfl, by
      rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0,
        fstStream_apply, sndStream_apply]⟩)
    fun p xy hxy m ↦ ?_
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq] at hx; rw [← sndStream_eq_oddSubseq] at hy
  have hbx := abs_sub_ofNat_le_of_mem_cauchyRepReal hx (m + 2)
  have hby := abs_sub_ofNat_le_of_mem_cauchyRepReal hy (m + 2)
  have htri : |xy.1 + xy.2 -
      ((Denumerable.ofNat ℚ (fstStream p (m + 2)) +
        Denumerable.ofNat ℚ (sndStream p (m + 2)) : ℚ) : ℝ)| ≤
      |xy.1 - (Denumerable.ofNat ℚ (fstStream p (m + 2)) : ℝ)| +
        |xy.2 - (Denumerable.ofNat ℚ (sndStream p (m + 2)) : ℝ)| := by
    push_cast
    have heq : xy.1 + xy.2 -
        ((Denumerable.ofNat ℚ (fstStream p (m + 2)) : ℝ) +
          (Denumerable.ofNat ℚ (sndStream p (m + 2)) : ℝ)) =
        (xy.1 - (Denumerable.ofNat ℚ (fstStream p (m + 2)) : ℝ)) +
          (xy.2 - (Denumerable.ofNat ℚ (sndStream p (m + 2)) : ℝ)) := by ring
    rw [heq]; exact abs_add_le _ _
  refine htri.trans ((add_le_add hbx hby).trans_eq ?_)
  rw [show -((m + 2 : ℕ) : ℤ) = -((m : ℤ) + 1) - 1 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

/-- Real subtraction $(x, y) \mapsto x - y$ is
`(cauchyRepReal.prod cauchyRepReal, cauchyRepReal)`-computable. -/
theorem isComputableMap_realSub :
    IsComputableMap (cauchyRepReal.prod cauchyRepReal) cauchyRepReal
      (((fun xy : ℝ × ℝ ↦ xy.1 - xy.2) : ℝ × ℝ → ℝ) : ℝ × ℝ →. ℝ) := by
  have hpair := (isComputableMap_fst cauchyRepReal cauchyRepReal).prodMk_total
    (isComputableMap_realNeg.comp_total (isComputableMap_snd cauchyRepReal cauchyRepReal))
  have hcomp := isComputableMap_realAdd.comp_total hpair
  have heq : ((fun xy : ℝ × ℝ ↦ xy.1 + xy.2) ∘
        fun z : ℝ × ℝ ↦ (z.1, ((- ·) ∘ Prod.snd) z)) =
      fun xy : ℝ × ℝ ↦ xy.1 - xy.2 := by funext xy; exact (sub_eq_add_neg xy.1 xy.2).symm
  rwa [heq] at hcomp

private def realMulBound (q r : ℚ) : ℕ := q.num.natAbs + r.num.natAbs + 2

private lemma computable_realMulBound : Computable₂ realMulBound :=
  (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp Computable.fst))
      (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp Computable.snd)))
    (Computable.const 2)).to₂

private lemma add_two_le_two_pow_realMulBound (q r : ℚ) :
    |(q : ℝ)| + |(r : ℝ)| + 2 ≤ (2 : ℝ) ^ realMulBound q r := by
  have hnum : ∀ t : ℚ, |(t : ℝ)| ≤ (t.num.natAbs : ℝ) := fun t ↦ by
    have hden : (1 : ℝ) ≤ (t.den : ℝ) := by exact_mod_cast t.den_pos
    rw [Rat.cast_def t, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t.den : ℝ)),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact div_le_self (by positivity) hden
  have hq := hnum q; have hr := hnum r
  have hnat : (realMulBound q r : ℝ) ≤ (2 : ℝ) ^ realMulBound q r := by
    exact_mod_cast Nat.lt_two_pow_self.le
  exact (show |(q : ℝ)| + |(r : ℝ)| + 2 ≤ (realMulBound q r : ℝ) by
    dsimp only [realMulBound]; push_cast; linarith).trans hnat

/-- Real multiplication $(x, y) \mapsto x y$ is
`(cauchyRepReal.prod cauchyRepReal, cauchyRepReal)`-computable. -/
theorem isComputableMap_realMul :
    IsComputableMap (cauchyRepReal.prod cauchyRepReal) cauchyRepReal
      (((fun xy : ℝ × ℝ ↦ xy.1 * xy.2) : ℝ × ℝ → ℝ) : ℝ × ℝ →. ℝ) := by
  let km : List ℕ → ℕ → ℕ := fun w m ↦
    m + realMulBound (Denumerable.ofNat ℚ (w.getD 0 0)) (Denumerable.ofNat ℚ (w.getD 1 0)) + 2
  have hq0 : Computable fun p : List ℕ × ℕ ↦ Denumerable.ofNat ℚ (p.1.getD 0 0) :=
    (Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0))
  have hq1 : Computable fun p : List ℕ × ℕ ↦ Denumerable.ofNat ℚ (p.1.getD 1 0) :=
    (Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 1))
  have h2km : Computable fun p : List ℕ × ℕ ↦ 2 * km p.1 p.2 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd (computable_realMulBound.comp hq0 hq1))
      (Computable.const 2))
  have hreq : Computable₂ fun (w : List ℕ) (m : ℕ) ↦ 2 * km w m + 2 :=
    (Primrec.nat_add.to_comp.comp h2km (Computable.const 2)).to₂
  have hval : Computable₂ fun (w : List ℕ) (m : ℕ) ↦
      Denumerable.ofNat ℚ (w.getD (2 * km w m) 0) *
        Denumerable.ofNat ℚ (w.getD (2 * km w m + 1) 0) :=
    (computable_rat_mul.comp
      ((Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst h2km))
      ((Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
        (Computable.succ.comp h2km)))).to₂
  let kp : (ℕ → ℕ) → ℕ → ℕ := fun p m ↦
    m + realMulBound (Denumerable.ofNat ℚ (p 0)) (Denumerable.ofNat ℚ (p 1)) + 2
  have hkm_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄, u <+: v → 2 * km u m + 2 ≤ u.length →
      km v m = km u m := fun _ _ _ huv hle ↦ by
    have := huv.length_le
    dsimp only [km]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      huv.getElem (by omega), huv.getElem (by omega)]
  refine isComputableMap_cauchyRepReal_of_req_val
    (req := fun w m ↦ 2 * km w m + 2)
    (val := fun w m ↦ Denumerable.ofNat ℚ (w.getD (2 * km w m) 0) *
      Denumerable.ofNat ℚ (w.getD (2 * km w m + 1) 0))
    (R := fun p m ↦ Denumerable.ofNat ℚ (fstStream p (kp p m)) *
      Denumerable.ofNat ℚ (sndStream p (kp p m)))
    hreq hval (fun u v m huv hle ↦ by rw [hkm_pref huv hle])
    (fun u v m huv hle ↦ by
      have := huv.length_le
      rw [hkm_pref huv hle, List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega), huv.getElem (by omega), huv.getElem (by omega)])
    (fun p m ↦ by
      let n := 2 * kp p m + 2
      have hkm_eq : km (prefixWord p n) m = kp p m := by
        dsimp only [km, kp]
        rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0]
      exact ⟨n, by simp [hkm_eq, n], by rw [hkm_eq, getD_prefixWord p (by omega) 0,
        getD_prefixWord p (by omega) 0, fstStream_apply, sndStream_apply]⟩)
    fun p xy hxy m ↦ ?_
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq] at hx; rw [← sndStream_eq_oddSubseq] at hy
  set q0 : ℚ := Denumerable.ofNat ℚ (fstStream p 0)
  set r0 : ℚ := Denumerable.ofNat ℚ (sndStream p 0)
  set B : ℕ := realMulBound q0 r0
  have hkp : kp p m = m + B + 2 := by simp [kp, B, q0, r0]
  set k : ℕ := kp p m
  set qk : ℚ := Denumerable.ofNat ℚ (fstStream p k)
  set rk : ℚ := Denumerable.ofNat ℚ (sndStream p k)
  have hB := add_two_le_two_pow_realMulBound q0 r0
  have hx0 : |xy.1 - (q0 : ℝ)| ≤ 1 := by
    have h0 := abs_sub_ofNat_le_of_mem_cauchyRepReal hx 0
    rwa [Nat.cast_zero, neg_zero, zpow_zero] at h0
  have hxB : |xy.1| ≤ (2 : ℝ) ^ B := by
    have h1 : |xy.1| ≤ |xy.1 - (q0 : ℝ)| + |(q0 : ℝ)| := by
      simpa using abs_add_le (xy.1 - (q0 : ℝ)) (q0 : ℝ)
    linarith [abs_nonneg (r0 : ℝ)]
  have hry_cau : |(r0 : ℝ) - (rk : ℝ)| ≤ 1 := by
    have h0 := (mem_cauchyRepReal_iff.mp hy).1 (Nat.zero_le k)
    rwa [Nat.cast_zero, neg_zero, zpow_zero] at h0
  have hrkB : |(rk : ℝ)| ≤ (2 : ℝ) ^ B := by
    have h1 : |(rk : ℝ)| ≤ |(rk : ℝ) - (r0 : ℝ)| + |(r0 : ℝ)| := by
      simpa using abs_add_le ((rk : ℝ) - (r0 : ℝ)) (r0 : ℝ)
    rw [abs_sub_comm] at hry_cau; linarith [abs_nonneg (q0 : ℝ)]
  have hsplit : |xy.1 * xy.2 - ((qk * rk : ℚ) : ℝ)| ≤
      |xy.1| * |xy.2 - (rk : ℝ)| + |xy.1 - (qk : ℝ)| * |(rk : ℝ)| := by
    push_cast
    have heq : xy.1 * xy.2 - (qk : ℝ) * (rk : ℝ) =
        xy.1 * (xy.2 - (rk : ℝ)) + (xy.1 - (qk : ℝ)) * (rk : ℝ) := by ring
    rw [heq]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have hterm1 := mul_le_mul hxB (abs_sub_ofNat_le_of_mem_cauchyRepReal hy k)
    (abs_nonneg _) (by positivity)
  have hterm2 := mul_le_mul (abs_sub_ofNat_le_of_mem_cauchyRepReal hx k) hrkB
    (abs_nonneg _) (zpow_nonneg (by positivity) _)
  refine hsplit.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  have hprod : (2 : ℝ) ^ B * (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    rw [← zpow_natCast (2 : ℝ) B, ← zpow_add₀ (by norm_num)]
    congr 1; have hk_eq : (k : ℤ) = (m : ℤ) + (B : ℤ) + 2 := by exact_mod_cast hkp
    omega
  rw [mul_comm ((2 : ℝ) ^ (-(k : ℤ))) ((2 : ℝ) ^ B), hprod,
    show -((m : ℤ) + 2) = -((m : ℤ) + 1) - 1 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private lemma isComputablePoint_prodMk {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {x : X} {y : Y}
    (hx : δX.IsComputablePoint x) (hy : δY.IsComputablePoint y) :
    (δX.prod δY).IsComputablePoint (x, y) := by
  obtain ⟨px, hcpx, hxp⟩ := Representation.isComputablePoint_iff.mp hx
  obtain ⟨py, hcpy, hyp⟩ := Representation.isComputablePoint_iff.mp hy
  exact Representation.isComputablePoint_iff.mpr
    ⟨pairStream px py, computable_pairStream hcpx hcpy,
      Representation.mem_prod_iff.mpr ⟨by simpa using hxp, by simpa using hyp⟩⟩

/-- The subring of $\mathbb{R}$ consisting of $\rho_C$-computable real numbers. -/
def computableRealSubring : Subring ℝ where
  carrier := {x : ℝ | cauchyRepReal.IsComputablePoint x}
  mul_mem' hx hy := isComputableMap_realMul.isComputablePoint_apply (isComputablePoint_prodMk hx hy)
  one_mem' := by simpa using isComputablePoint_cauchyRepReal_rat 1
  add_mem' hx hy := isComputableMap_realAdd.isComputablePoint_apply (isComputablePoint_prodMk hx hy)
  zero_mem' := by simpa using isComputablePoint_cauchyRepReal_rat 0
  neg_mem' hx := isComputableMap_realNeg.isComputablePoint_apply hx

/-- Definitional carrier characterization for `computableRealSubring`. -/
theorem computableRealSubring_def :
    (computableRealSubring : Set ℝ) = {x : ℝ | cauchyRepReal.IsComputablePoint x} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `computableRealSubring`. -/
@[simp, grind =] theorem mem_computableRealSubring_iff {x : ℝ} :
    x ∈ computableRealSubring ↔ cauchyRepReal.IsComputablePoint x := Iff.rfl

/-- Scalar multiplication $x \mapsto c x$ by any computable real $c$ is
`(cauchyRepReal, cauchyRepReal)`-computable. -/
theorem isComputableMap_constMul {c : ℝ} (hc : cauchyRepReal.IsComputablePoint c) :
    IsComputableMap cauchyRepReal cauchyRepReal (((c * ·) : ℝ → ℝ) : ℝ →. ℝ) := by
  have hid : IsComputableMap cauchyRepReal cauchyRepReal ((id : ℝ → ℝ) : ℝ →. ℝ) :=
    IsComputableMap.id cauchyRepReal
  exact isComputableMap_realMul.comp_total
    ((IsComputableMap.const cauchyRepReal hc).prodMk_total hid)

/-- Nonnegative scalar multiplication $x \mapsto c x$ by a computable real $c \ge 0$ is
`(cauchyRepIci, cauchyRepIci)`-computable on $[0, \infty)$. -/
theorem isComputableMap_constMul_cauchyRepIci {c : ℝ} (hc0 : 0 ≤ c)
    (hc : cauchyRepReal.IsComputablePoint c) :
    IsComputableMap cauchyRepIci cauchyRepIci
      (((fun x : Set.Ici (0 : ℝ) ↦ ⟨c * x.val, mul_nonneg hc0 x.property⟩) :
          Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) :
        Set.Ici (0 : ℝ) →. Set.Ici (0 : ℝ)) := by
  rw [cauchyRepIci_def, isComputableMap_subtype_lift_iff]
  exact (isComputableMap_constMul hc).comp_total
    (isComputableMap_subtypeVal cauchyRepReal (· ∈ Set.Ici (0 : ℝ)))

/-- Scalar multiplication $x \mapsto 3x$ on $[0, \infty)$. -/
def mulThreeIci (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
    ⟨3 * x.val, mul_nonneg (by norm_num) x.property⟩

/-- Definitional equality for `mulThreeIci`. -/
theorem mulThreeIci_def (x : Set.Ici (0 : ℝ)) :
    mulThreeIci x = ⟨3 * x.val, mul_nonneg (by norm_num) x.property⟩ := by rfl

/-- Coercing `mulThreeIci x` to `ℝ` evaluates to `3 * x.1`. -/
@[simp, grind =] theorem coe_mulThreeIci (x : Set.Ici (0 : ℝ)) :
    (mulThreeIci x : ℝ) = 3 * x.val := by rfl

/-- Scalar multiplication by $3$ (`mulThreeIci`) is `(cauchyRepIci, cauchyRepIci)`-computable on
$[0, \infty)$. -/
theorem isComputableMap_mulThree_cauchyRepIci :
    IsComputableMap cauchyRepIci cauchyRepIci
      (mulThreeIci : Set.Ici (0 : ℝ) →. Set.Ici (0 : ℝ)) :=
  isComputableMap_constMul_cauchyRepIci (by norm_num : (0 : ℝ) ≤ 3)
    (by simpa using isComputablePoint_cauchyRepReal_rat 3)

end RingOperations

/-! ### Unsigned naive decimal representation and Turing's theorem -/

section DecimalRepresentation

private lemma hasSum_const_div_ten_pow_succ (d : ℝ) :
    HasSum (fun k : ℕ ↦ d / (10 : ℝ) ^ (k + 1)) (d / 9) := by
  have hgeo :=
    (hasSum_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by positivity) (by norm_num)).mul_left
      (d / 10)
  have heq : (fun k : ℕ ↦ (d / 10) * (1 / 10 : ℝ) ^ k) =
      fun k : ℕ ↦ d / (10 : ℝ) ^ (k + 1) := by funext k; rw [div_pow, one_pow]; ring
  rwa [heq, show (d / 10) * (1 - (1 / 10 : ℝ))⁻¹ = d / 9 by ring] at hgeo

/-- A stream $p : \mathbb{N} \to \mathbb{N}$ belongs to $\mathrm{dom}(\rho_{10})$ if
$p(k + 1) \le 9$ for every $k \in \mathbb{N}$. -/
def IsDecimalStream (p : ℕ → ℕ) : Prop := ∀ k : ℕ, p (k + 1) ≤ 9

/-- Definitional equality for `IsDecimalStream`. -/
theorem isDecimalStream_def (p : ℕ → ℕ) : IsDecimalStream p = ∀ k : ℕ, p (k + 1) ≤ 9 := by rfl

/-- Unfolding equivalence for `IsDecimalStream`. -/
@[simp, grind =] theorem isDecimalStream_iff {p : ℕ → ℕ} :
    IsDecimalStream p ↔ ∀ k : ℕ, p (k + 1) ≤ 9 := Iff.rfl

/-- Positive non-vacuity witness: the zero stream is a decimal stream. -/
theorem exists_isDecimalStream : ∃ p : ℕ → ℕ, IsDecimalStream p :=
  ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le 9⟩

/-- Negative non-tautology witness: the constant-$10$ stream is not a decimal stream. -/
theorem exists_not_isDecimalStream : ∃ p : ℕ → ℕ, ¬ IsDecimalStream p :=
  ⟨fun _ ↦ 10, fun h ↦ by have h0 := h 0; norm_num at h0⟩

/-- Evaluates a stream $p : \mathbb{N} \to \mathbb{N}$ as the unsigned decimal series
$p(0) + \sum_{k=0}^\infty p(k + 1) \cdot 10^{-(k + 1)}$. -/
noncomputable def decimalStreamEval (p : ℕ → ℕ) : ℝ :=
  (p 0 : ℝ) + ∑' k : ℕ, (p (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1)

/-- Definitional equality for `decimalStreamEval`. -/
theorem decimalStreamEval_def (p : ℕ → ℕ) :
    decimalStreamEval p = (p 0 : ℝ) + ∑' k : ℕ, (p (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1) := by rfl

/-- Evaluating `decimalStreamEval` at the constant-zero stream yields `0`. -/
@[simp, grind =] theorem decimalStreamEval_zero : decimalStreamEval (fun _ ↦ 0) = 0 := by
  simp [decimalStreamEval]

/-- For any decimal stream $p$, the fractional digit series $\sum_{k=0}^\infty p(k + 1) / 10^{k+1}$
is summable in $\mathbb{R}$. -/
theorem IsDecimalStream.summable_decimalDigits {p : ℕ → ℕ} (hp : IsDecimalStream p) :
    Summable fun k : ℕ ↦ (p (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ div_le_div_of_nonneg_right (by exact_mod_cast hp k) (by positivity))
    (hasSum_const_div_ten_pow_succ 9).summable

/-- Every decimal stream evaluates to at least its integer part $p(0)$. -/
theorem IsDecimalStream.le_decimalStreamEval {p : ℕ → ℕ} (hp : IsDecimalStream p) :
    (p 0 : ℝ) ≤ decimalStreamEval p := by
  rw [decimalStreamEval_def]
  linarith [hp.summable_decimalDigits.hasSum.nonneg fun _ ↦ by positivity]

/-- Every decimal stream evaluates to a nonnegative real number. -/
theorem IsDecimalStream.decimalStreamEval_nonneg {p : ℕ → ℕ} (hp : IsDecimalStream p) :
    0 ≤ decimalStreamEval p :=
  (Nat.cast_nonneg (p 0)).trans hp.le_decimalStreamEval

/-- Every decimal stream evaluates to at most $p(0) + 1$. -/
theorem IsDecimalStream.decimalStreamEval_le_add_one {p : ℕ → ℕ} (hp : IsDecimalStream p) :
    decimalStreamEval p ≤ (p 0 : ℝ) + 1 := by
  rw [decimalStreamEval_def]
  have hle := hp.summable_decimalDigits.tsum_le_tsum
    (fun k ↦ div_le_div_of_nonneg_right (by exact_mod_cast hp k) (by positivity))
    (hasSum_const_div_ten_pow_succ 9).summable
  have h9 : ∑' k : ℕ, (9 : ℝ) / (10 : ℝ) ^ (k + 1) = 1 := by
    simpa using (hasSum_const_div_ten_pow_succ 9).tsum_eq
  linarith

/-- Surjectivity onto $[0, \infty)$: every nonnegative real $x \ge 0$ is the decimal evaluation of
at least one decimal stream. -/
theorem exists_isDecimalStream_decimalStreamEval_eq {x : ℝ} (hx : 0 ≤ x) :
    ∃ p : ℕ → ℕ, IsDecimalStream p ∧ decimalStreamEval p = x := by
  let y : ℝ := x - (⌊x⌋₊ : ℝ)
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hx)
  have hy1 : y < 1 := by dsimp only [y]; linarith [Nat.lt_floor_add_one x]
  let a : ℕ → ℕ := fun k ↦ ⌊(10 : ℝ) ^ k * y⌋₊
  have ha0 : a 0 = 0 := by dsimp only [a]; rw [pow_zero, one_mul]; exact Nat.floor_eq_zero.mpr hy1
  have ha_le : ∀ k : ℕ, 10 * a k ≤ a (k + 1) := fun k ↦ by
    refine Nat.le_floor ?_
    have hfl := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ k) hy0)
    push_cast; rw [pow_succ']; linarith
  have ha_lt : ∀ k : ℕ, a (k + 1) < 10 * a k + 10 := fun k ↦ by
    have h1 : (a (k + 1) : ℝ) ≤ (10 : ℝ) ^ (k + 1) * y :=
      Nat.floor_le (mul_nonneg (by positivity) hy0)
    have h2 : (10 : ℝ) ^ k * y < (a k : ℝ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast (show (a (k + 1) : ℝ) < ((10 * a k + 10 : ℕ) : ℝ) by
      push_cast; rw [pow_succ'] at h1; linarith)
  let p : ℕ → ℕ := fun n ↦ match n with | 0 => ⌊x⌋₊ | k + 1 => a (k + 1) - 10 * a k
  have hp : IsDecimalStream p := fun k ↦ by have hlt := ha_lt k; dsimp only [p]; omega
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (p (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1) = (a N : ℝ) / (10 : ℝ) ^ N := by
    intro N; induction N with
    | zero => simp [ha0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : (p (N + 1) : ℝ) = (a (N + 1) : ℝ) - 10 * (a N : ℝ) := by
        dsimp only [p]; rw [Nat.cast_sub (ha_le N), Nat.cast_mul, Nat.cast_ofNat]
      rw [hcast, pow_succ]
      have hne : (10 : ℝ) ^ N ≠ 0 := by positivity
      field_simp; ring
  have htend : Filter.Tendsto (fun N : ℕ ↦ (a N : ℝ) / (10 : ℝ) ^ N) Filter.atTop (𝓝 y) := by
    have hinv := (tendsto_const_nhds (x := y)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (10 : ℝ)⁻¹) (by positivity) (by norm_num))
    rw [sub_zero] at hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinv tendsto_const_nhds
      (fun N ↦ ?_) (fun N ↦ ?_)
    · have hlt : (10 : ℝ) ^ N * y < (a N : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
      have hmul : (y - 1 / (10 : ℝ) ^ N) * (10 : ℝ) ^ N = (10 : ℝ) ^ N * y - 1 := by field_simp
      linarith
    · exact (div_le_iff₀ (by positivity)).mpr
        (by linarith [Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ N) hy0)])
  have hhasSum := (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) y).mpr
    (htend.congr fun N ↦ (hpart N).symm)
  exact ⟨p, hp, by rw [decimalStreamEval_def, hhasSum.tsum_eq]; dsimp only [p, y]; ring⟩

/-- The unsigned naive base-$10$ decimal representation $\rho_{10}$ of $[0, \infty)$. -/
noncomputable def decimalRepIci : Representation (Set.Ici (0 : ℝ)) where
  toPFun p := ⟨IsDecimalStream p, fun hp ↦ ⟨decimalStreamEval p, hp.decimalStreamEval_nonneg⟩⟩
  surjective x := by
    obtain ⟨p, hp, hpeq⟩ := exists_isDecimalStream_decimalStreamEval_eq x.property
    exact ⟨p, hp, Subtype.ext hpeq⟩

/-- Definitional evaluation formula for `decimalRepIci`. -/
theorem decimalRepIci_apply_def (p : ℕ → ℕ) :
    decimalRepIci p =
      ⟨IsDecimalStream p, fun hp ↦ ⟨decimalStreamEval p, hp.decimalStreamEval_nonneg⟩⟩ := by rfl

/-- Domain characterization for `decimalRepIci`. -/
@[simp, grind =] theorem dom_decimalRepIci_iff {p : ℕ → ℕ} :
    (decimalRepIci p).Dom ↔ IsDecimalStream p := Iff.rfl

/-- Membership characterization for `decimalRepIci`. -/
@[simp, grind =] theorem mem_decimalRepIci_iff {p : ℕ → ℕ} {x : Set.Ici (0 : ℝ)} :
    x ∈ decimalRepIci p ↔ IsDecimalStream p ∧ decimalStreamEval p = x.val := by
  rw [decimalRepIci_apply_def, Part.mem_mk_iff]
  exact ⟨fun ⟨hp, hx⟩ ↦ ⟨hp, congrArg Subtype.val hx⟩, fun ⟨hp, hx⟩ ↦ ⟨hp, Subtype.ext hx⟩⟩

/-- Exact characterization of $\rho_{10}$-names of $1$: a decimal stream $p$ evaluates to $1$ iff
$p = (1, 0, 0, \dots)$ or $p = (0, 9, 9, \dots)$. -/
theorem IsDecimalStream.decimalStreamEval_eq_one_iff {p : ℕ → ℕ} (hp : IsDecimalStream p) :
    decimalStreamEval p = 1 ↔
      (p 0 = 1 ∧ ∀ k : ℕ, p (k + 1) = 0) ∨ (p 0 = 0 ∧ ∀ k : ℕ, p (k + 1) = 9) := by
  refine ⟨fun heval ↦ ?_, ?_⟩
  · have hp0_le : p 0 ≤ 1 := by exact_mod_cast (heval ▸ hp.le_decimalStreamEval : (p 0 : ℝ) ≤ 1)
    rcases (by omega : p 0 = 0 ∨ p 0 = 1) with hp0 | hp0
    · right; refine ⟨hp0, fun k ↦ ?_⟩
      have htsum : ∑' j : ℕ, (p (j + 1) : ℝ) / (10 : ℝ) ^ (j + 1) = 1 := by
        rwa [decimalStreamEval_def, hp0, Nat.cast_zero, zero_add] at heval
      have hsub := (hasSum_const_div_ten_pow_succ 9).sub hp.summable_decimalDigits.hasSum
      rw [htsum, show (9 : ℝ) / 9 - 1 = 0 by ring] at hsub
      have hdiff := hsub.congr_fun fun j ↦ sub_div _ _ _
      have hterm0 : ∀ j : ℕ, 0 ≤ ((9 : ℝ) - (p (j + 1) : ℝ)) / (10 : ℝ) ^ (j + 1) :=
        fun j ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp j)) (by positivity)
      have heq0 := le_antisymm (le_hasSum hdiff k fun j _ ↦ hterm0 j) (hterm0 k)
      have hsub0 := (div_eq_zero_iff.mp heq0).resolve_right (by positivity)
      exact_mod_cast (show (p (k + 1) : ℝ) = (9 : ℕ) by push_cast; linarith)
    · left; refine ⟨hp0, fun k ↦ ?_⟩
      have htsum : ∑' j : ℕ, (p (j + 1) : ℝ) / (10 : ℝ) ^ (j + 1) = 0 := by
        rw [decimalStreamEval_def, hp0, Nat.cast_one] at heval; linarith
      have hhas0 : HasSum (fun j : ℕ ↦ (p (j + 1) : ℝ) / (10 : ℝ) ^ (j + 1)) 0 :=
        htsum ▸ hp.summable_decimalDigits.hasSum
      have heq0 := le_antisymm (le_hasSum hhas0 k fun _ _ ↦ by positivity) (by positivity)
      exact_mod_cast (div_eq_zero_iff.mp heq0).resolve_right (by positivity)
  · rintro (⟨hp0, hzero⟩ | ⟨hp0, hnine⟩)
    · rw [decimalStreamEval_def, hp0]; simp [hzero]
    · rw [decimalStreamEval_def, hp0, Nat.cast_zero, zero_add]
      have heq : (fun k : ℕ ↦ (p (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1)) =
          fun k : ℕ ↦ (9 : ℝ) / (10 : ℝ) ^ (k + 1) := by funext k; simp [hnine k]
      rw [heq, (hasSum_const_div_ten_pow_succ 9).tsum_eq]; norm_num

private def decPartialRat (w : List ℕ) (n : ℕ) : ℚ :=
  Nat.rec (w.getD 0 0 : ℚ) (fun k acc ↦ acc + (w.getD (k + 1) 0 : ℚ) / (10 : ℚ) ^ (k + 1)) n

private lemma decPartialRat_eq_sum (w : List ℕ) (n : ℕ) :
    decPartialRat w n =
      (w.getD 0 0 : ℚ) + ∑ k ∈ Finset.range n, (w.getD (k + 1) 0 : ℚ) / (10 : ℚ) ^ (k + 1) := by
  induction n with
  | zero => simp [decPartialRat]
  | succ n ih =>
    change decPartialRat w n + (w.getD (n + 1) 0 : ℚ) / (10 : ℚ) ^ (n + 1) = _
    rw [ih, Finset.sum_range_succ, add_assoc]

private lemma computable_decPartialRat : Computable₂ decPartialRat := by
  have hbase : Computable fun p : List ℕ × ℕ ↦ (p.1.getD 0 0 : ℚ) :=
    computable_rat_ofNat.comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0))
  have hdigit : Computable fun q : (List ℕ × ℕ) × (ℕ × ℚ) ↦ (q.1.1.getD (q.2.1 + 1) 0 : ℚ) :=
    computable_rat_ofNat.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp
      (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  have hpow : Computable fun q : (List ℕ × ℕ) × (ℕ × ℚ) ↦ (10 : ℚ) ^ (q.2.1 + 1) :=
    computable_rat_pow.comp (Computable.const 10)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec Computable.snd hbase
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (computable_rat_div.comp hdigit hpow)).to₂).to₂

/-- The identity map on $[0, \infty)$ is `(decimalRepIci, cauchyRepIci)`-computable
($\rho_{10} \le_c \rho_C|_{[0, \infty)}$). -/
theorem isComputableMap_id_decimalRepIci_cauchyRepIci :
    IsComputableMap decimalRepIci cauchyRepIci (PFun.id (Set.Ici (0 : ℝ))) := by
  have hid_eq : PFun.id (Set.Ici (0 : ℝ)) =
      ((id : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) →. Set.Ici (0 : ℝ)) := rfl
  rw [hid_eq, cauchyRepIci_def, isComputableMap_subtype_lift_iff]
  refine isComputableMap_cauchyRepReal_of_req_val
    (req := fun _ m ↦ m + 2) (val := fun w m ↦ decPartialRat w (m + 1))
    (R := fun p m ↦ (p 0 : ℚ) + ∑ k ∈ Finset.range (m + 1), (p (k + 1) : ℚ) / (10 : ℚ) ^ (k + 1))
    (Computable.succ.comp (Computable.succ.comp Computable.snd)).to₂
    (computable_decPartialRat.comp Computable.fst (Computable.succ.comp Computable.snd)).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun u v m huv hle ↦ by
      have hgd : ∀ i < u.length, v.getD i 0 = u.getD i 0 := fun i hi ↦ by
        rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hi huv.length_le),
          List.getD_eq_getElem _ _ hi, huv.getElem hi]
      rw [decPartialRat_eq_sum, decPartialRat_eq_sum, hgd 0 (by omega)]
      exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [hgd (k + 1) (by omega)]))
    (fun p m ↦ ⟨m + 2, le_rfl, by
      rw [decPartialRat_eq_sum, getD_prefixWord p (by omega) 0]
      exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [getD_prefixWord p (by omega) 0])⟩)
    fun p x hxp m ↦ ?_
  obtain ⟨hp, heval⟩ := mem_decimalRepIci_iff.mp hxp
  change |x.val - _| ≤ _; rw [← heval, decimalStreamEval_def]
  have hsplit := hp.summable_decimalDigits.sum_add_tsum_nat_add (m + 1)
  have hdiff : (p 0 : ℝ) + (∑' k : ℕ, (p (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1)) -
      (((p 0 : ℚ) + ∑ k ∈ Finset.range (m + 1), (p (k + 1) : ℚ) / (10 : ℚ) ^ (k + 1) : ℚ) : ℝ) =
      ∑' j : ℕ, (p (j + (m + 1) + 1) : ℝ) / (10 : ℝ) ^ (j + (m + 1) + 1) := by
    push_cast; rw [← hsplit]; ring
  have htail_sum : Summable fun j : ℕ ↦
      (p (j + (m + 1) + 1) : ℝ) / (10 : ℝ) ^ (j + (m + 1) + 1) :=
    (summable_nat_add_iff (m + 1)).mpr hp.summable_decimalDigits
  rw [hdiff, abs_of_nonneg (htail_sum.hasSum.nonneg fun _ ↦ by positivity)]
  have h9tail : HasSum (fun j : ℕ ↦ (9 : ℝ) / (10 : ℝ) ^ (j + (m + 1) + 1))
      (1 / (10 : ℝ) ^ (m + 1)) := by
    have hmul := (hasSum_const_div_ten_pow_succ 9).mul_left (1 / (10 : ℝ) ^ (m + 1))
    have heq : (fun j : ℕ ↦ (1 / (10 : ℝ) ^ (m + 1)) * ((9 : ℝ) / (10 : ℝ) ^ (j + 1))) =
        fun j : ℕ ↦ (9 : ℝ) / (10 : ℝ) ^ (j + (m + 1) + 1) := by
      funext j
      have hpow : (10 : ℝ) ^ (j + (m + 1) + 1) = (10 : ℝ) ^ (m + 1) * (10 : ℝ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    rwa [heq, show (1 / (10 : ℝ) ^ (m + 1)) * ((9 : ℝ) / 9) = 1 / (10 : ℝ) ^ (m + 1) by ring]
      at hmul
  have hle_ten := (htail_sum.tsum_le_tsum
    (fun j ↦ div_le_div_of_nonneg_right (by exact_mod_cast hp (j + (m + 1))) (by positivity))
    h9tail.summable).trans_eq h9tail.tsum_eq
  have hz : (2 : ℝ) ^ (-((m : ℤ) + 1)) = 1 / (2 : ℝ) ^ (m + 1) := by
    rw [zpow_neg, one_div]; exact_mod_cast rfl
  rw [hz]
  exact hle_ten.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by norm_num) (m + 1)))

private def qLowStream (N i : ℕ) : ℕ := if i = 0 then 0 else if i ≤ N then 3 else 0

private def qHighStream (N i : ℕ) : ℕ :=
  if i = 0 then 0 else if i ≤ N then 3 else if i = N + 1 then 4 else 0

private lemma decimalStreamEval_eq_sum_of_support {p : ℕ → ℕ} (hp0 : p 0 = 0) (M : ℕ)
    (hzero : ∀ k : ℕ, M ≤ k → p (k + 1) = 0) :
    decimalStreamEval p = ∑ k ∈ Finset.range M, (p (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1) := by
  rw [decimalStreamEval_def, hp0, Nat.cast_zero, zero_add, tsum_eq_sum (s := Finset.range M)]
  intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [hzero k hk]

private lemma three_mul_decimalStreamEval_qLow (N : ℕ) :
    3 * decimalStreamEval (qLowStream N) < 1 := by
  have h9split := (hasSum_const_div_ten_pow_succ 9).summable.sum_add_tsum_nat_add N
  have h9total : ∑' k : ℕ, (9 : ℝ) / (10 : ℝ) ^ (k + 1) = 1 := by
    simpa using (hasSum_const_div_ten_pow_succ 9).tsum_eq
  have heval : decimalStreamEval (qLowStream N) =
      ∑ k ∈ Finset.range N, (3 : ℝ) / (10 : ℝ) ^ (k + 1) := by
    rw [decimalStreamEval_eq_sum_of_support rfl N
      (fun k hk ↦ by dsimp only [qLowStream]; split_ifs <;> omega)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk' : qLowStream N (k + 1) = 3 := by dsimp only [qLowStream]; split_ifs <;> omega
    simp [hk']
  have htail_sum : Summable fun j : ℕ ↦ (9 : ℝ) / (10 : ℝ) ^ (j + N + 1) :=
    (summable_nat_add_iff N).mpr (hasSum_const_div_ten_pow_succ 9).summable
  have htail_pos : 0 < ∑' j : ℕ, (9 : ℝ) / (10 : ℝ) ^ (j + N + 1) :=
    (by positivity : (0 : ℝ) < (9 : ℝ) / (10 : ℝ) ^ (0 + N + 1)).trans_le
      (le_hasSum htail_sum.hasSum 0 fun _ _ ↦ by positivity)
  rw [heval, Finset.mul_sum]
  have hsum_eq : (∑ x ∈ Finset.range N, 3 * ((3 : ℝ) / (10 : ℝ) ^ (x + 1))) =
      ∑ x ∈ Finset.range N, (9 : ℝ) / (10 : ℝ) ^ (x + 1) := Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma one_lt_three_mul_decimalStreamEval_qHigh (N : ℕ) :
    1 < 3 * decimalStreamEval (qHighStream N) := by
  have h9split := (hasSum_const_div_ten_pow_succ 9).summable.sum_add_tsum_nat_add N
  have h9total : ∑' k : ℕ, (9 : ℝ) / (10 : ℝ) ^ (k + 1) = 1 := by
    simpa using (hasSum_const_div_ten_pow_succ 9).tsum_eq
  have heval : decimalStreamEval (qHighStream N) =
      (∑ k ∈ Finset.range N, (3 : ℝ) / (10 : ℝ) ^ (k + 1)) + (4 : ℝ) / (10 : ℝ) ^ (N + 1) := by
    rw [decimalStreamEval_eq_sum_of_support rfl (N + 1)
      (fun k hk ↦ by dsimp only [qHighStream]; split_ifs <;> omega), Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk' : qHighStream N (k + 1) = 3 := by dsimp only [qHighStream]; split_ifs <;> omega
      simp [hk']
    · have hN' : qHighStream N (N + 1) = 4 := by dsimp only [qHighStream]; split_ifs <;> omega
      simp [hN']
  have h9tail_eq :
      ∑' j : ℕ, (9 : ℝ) / (10 : ℝ) ^ (j + N + 1) = (10 : ℝ) / (10 : ℝ) ^ (N + 1) := by
    have hmul := (hasSum_const_div_ten_pow_succ 9).mul_left (1 / (10 : ℝ) ^ N)
    have heq : (fun j : ℕ ↦ (1 / (10 : ℝ) ^ N) * ((9 : ℝ) / (10 : ℝ) ^ (j + 1))) =
        fun j : ℕ ↦ (9 : ℝ) / (10 : ℝ) ^ (j + N + 1) := by
      funext j
      have hpow : (10 : ℝ) ^ (j + N + 1) = (10 : ℝ) ^ N * (10 : ℝ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    rw [heq] at hmul; rw [hmul.tsum_eq, pow_succ]
    have hne : (10 : ℝ) ^ N ≠ 0 := by positivity
    field_simp
  rw [heval, mul_add, Finset.mul_sum]
  have hsum_eq : (∑ x ∈ Finset.range N, 3 * ((3 : ℝ) / (10 : ℝ) ^ (x + 1))) =
      ∑ x ∈ Finset.range N, (9 : ℝ) / (10 : ℝ) ^ (x + 1) := Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlt_frac : (10 : ℝ) / (10 : ℝ) ^ (N + 1) < 3 * ((4 : ℝ) / (10 : ℝ) ^ (N + 1)) := by
    rw [show 3 * ((4 : ℝ) / (10 : ℝ) ^ (N + 1)) = (12 : ℝ) / (10 : ℝ) ^ (N + 1) by ring]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

/-- **Turing's decimal discontinuity theorem (subspace form)**: there is no continuous map
$G : \mathrm{dom}(\rho_{10}) \to \mathrm{dom}(\rho_{10})$ satisfying
$\rho_{10}(G(p)) = 3 \rho_{10}(p)$ for all $p \in \mathrm{dom}(\rho_{10})$. -/
theorem not_exists_continuous_subspace_decimal_mulThree :
    ¬ ∃ G : {p : ℕ → ℕ // IsDecimalStream p} → {p : ℕ → ℕ // IsDecimalStream p},
      Continuous G ∧ ∀ p : {p : ℕ → ℕ // IsDecimalStream p},
        decimalStreamEval (G p).val = 3 * decimalStreamEval p.val := by
  rintro ⟨G, hGcont, hGeval⟩
  let pStar : {p : ℕ → ℕ // IsDecimalStream p} :=
    ⟨fun i ↦ if i = 0 then 0 else 3, fun _ ↦ by simp⟩
  let qLow : ℕ → {p : ℕ → ℕ // IsDecimalStream p} := fun N ↦
    ⟨qLowStream N, fun _ ↦ by dsimp only [qLowStream]; split_ifs <;> omega⟩
  let qHigh : ℕ → {p : ℕ → ℕ // IsDecimalStream p} := fun N ↦
    ⟨qHighStream N, fun _ ↦ by dsimp only [qHighStream]; split_ifs <;> omega⟩
  have hpStar_eval : decimalStreamEval pStar.val = 1 / 3 := by
    rw [decimalStreamEval_def]
    have heq : (fun k : ℕ ↦ (pStar.val (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ (3 : ℝ) / (10 : ℝ) ^ (k + 1) := by funext k; simp [pStar]
    simp only [pStar, ↓reduceIte, Nat.cast_zero, zero_add, heq,
      (hasSum_const_div_ten_pow_succ 3).tsum_eq]
    norm_num
  have hGpStar_eval : decimalStreamEval (G pStar).val = 1 := by
    rw [hGeval pStar, hpStar_eval]; norm_num
  have htend_low : Filter.Tendsto qLow Filter.atTop (𝓝 pStar) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop i] with N hNi
    dsimp only [qLow, qLowStream, pStar]; split_ifs <;> omega
  have htend_high : Filter.Tendsto qHigh Filter.atTop (𝓝 pStar) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop i] with N hNi
    dsimp only [qHigh, qHighStream, pStar]; split_ifs <;> omega
  have hhead_cont : Continuous fun p : {p : ℕ → ℕ // IsDecimalStream p} ↦ (G p).val 0 :=
    (continuous_apply 0).comp (continuous_subtypeVal.comp hGcont)
  have hev_low : ∀ᶠ N in Filter.atTop, (G (qLow N)).val 0 = (G pStar).val 0 := by
    simpa [nhds_discrete] using (hhead_cont.tendsto pStar).comp htend_low
  have hev_high : ∀ᶠ N in Filter.atTop, (G (qHigh N)).val 0 = (G pStar).val 0 := by
    simpa [nhds_discrete] using (hhead_cont.tendsto pStar).comp htend_high
  obtain ⟨N, hN_low, hN_high⟩ := (hev_low.and hev_high).exists
  rcases (G pStar).property.decimalStreamEval_eq_one_iff.mp hGpStar_eval with ⟨hhead1, -⟩ |
      ⟨hhead0, -⟩
  · have hGlow_ge := (G (qLow N)).property.le_decimalStreamEval
    rw [hN_low, hhead1, Nat.cast_one] at hGlow_ge
    linarith [hGeval (qLow N), three_mul_decimalStreamEval_qLow N]
  · have hGhigh_le := (G (qHigh N)).property.decimalStreamEval_le_add_one
    rw [hN_high, hhead0, Nat.cast_zero, zero_add] at hGhigh_le
    linarith [hGeval (qHigh N), one_lt_three_mul_decimalStreamEval_qHigh N]

/-- Multiplication by $3$ (`mulThreeIci`) is *not* `(decimalRepIci, decimalRepIci)`-continuous on
$[0, \infty)$. -/
theorem not_isContinuousMap_mulThree_decimalRepIci :
    ¬ IsContinuousMap decimalRepIci decimalRepIci
        (mulThreeIci : Set.Ici (0 : ℝ) →. Set.Ici (0 : ℝ)) := by
  intro hcont
  obtain ⟨F, hF, hreal⟩ := isContinuousMap_iff.mp hcont
  have hspec : ∀ p : {p : ℕ → ℕ // IsDecimalStream p},
      ∃ q ∈ F p.val, IsDecimalStream q ∧ decimalStreamEval q = 3 * decimalStreamEval p.val :=
          fun p ↦ by
    let x : Set.Ici (0 : ℝ) := ⟨decimalStreamEval p.val, p.property.decimalStreamEval_nonneg⟩
    have hxp : x ∈ decimalRepIci p.val := mem_decimalRepIci_iff.mpr ⟨p.property, rfl⟩
    obtain ⟨q, hqp, hmq⟩ := isRealizer_lift_iff.mp hreal hxp
    obtain ⟨hqdec, hqeval⟩ := mem_decimalRepIci_iff.mp hmq
    exact ⟨q, hqp, hqdec, hqeval⟩
  have hdom : ∀ p : {p : ℕ → ℕ // IsDecimalStream p}, (F p.val).Dom := fun p ↦ by
    obtain ⟨q, hqp, -⟩ := hspec p; exact Part.dom_iff_mem.mpr ⟨q, hqp⟩
  let toDom : {p : ℕ → ℕ // IsDecimalStream p} → {r : ℕ → ℕ // (F r).Dom} := fun p ↦ ⟨p.val, hdom p⟩
  let g : {p : ℕ → ℕ // IsDecimalStream p} → (ℕ → ℕ) :=
      fun p ↦ (F (toDom p).val).get (toDom p).property
  have hg_cont : Continuous g := hF.continuous_dom.comp (continuous_subtypeVal.subtype_mk hdom)
  have hg_spec : ∀ p : {p : ℕ → ℕ // IsDecimalStream p},
      IsDecimalStream (g p) ∧ decimalStreamEval (g p) = 3 * decimalStreamEval p.val := fun p ↦ by
    obtain ⟨q, hqp, hqdec, hqeval⟩ := hspec p
    have hgeq : g p = q := Part.mem_unique (Part.get_mem (hdom p)) hqp
    exact ⟨hgeq ▸ hqdec, hgeq ▸ hqeval⟩
  exact not_exists_continuous_subspace_decimal_mulThree
    ⟨fun p ↦ ⟨g p, (hg_spec p).1⟩, hg_cont.subtype_mk fun p ↦ (hg_spec p).1, fun p ↦ (hg_spec p).2⟩

/-- Multiplication by $3$ (`mulThreeIci`) is *not* `(decimalRepIci, decimalRepIci)`-computable on
$[0, \infty)$. -/
theorem not_isComputableMap_mulThree_decimalRepIci :
    ¬ IsComputableMap decimalRepIci decimalRepIci
        (mulThreeIci : Set.Ici (0 : ℝ) →. Set.Ici (0 : ℝ)) :=
  fun h ↦ not_isContinuousMap_mulThree_decimalRepIci h.isContinuousMap

/-- The identity map on $[0, \infty)$ is *not* `(cauchyRepIci, decimalRepIci)`-continuous
($\rho_C|_{[0, \infty)} \not\le_t \rho_{10}$). -/
theorem not_isContinuousMap_id_cauchyRepIci_decimalRepIci :
    ¬ IsContinuousMap cauchyRepIci decimalRepIci (PFun.id (Set.Ici (0 : ℝ))) := by
  intro hid
  have hcomp := hid.comp (isComputableMap_mulThree_cauchyRepIci.isContinuousMap.comp
    isComputableMap_id_decimalRepIci_cauchyRepIci.isContinuousMap)
  rw [PFun.comp_id, PFun.id_comp] at hcomp
  exact not_isContinuousMap_mulThree_decimalRepIci hcomp

/-- The identity map on $[0, \infty)$ is *not* `(cauchyRepIci, decimalRepIci)`-computable
($\rho_C|_{[0, \infty)} \not\le_c \rho_{10}$). -/
theorem not_isComputableMap_id_cauchyRepIci_decimalRepIci :
    ¬ IsComputableMap cauchyRepIci decimalRepIci (PFun.id (Set.Ici (0 : ℝ))) :=
  fun h ↦ not_isContinuousMap_id_cauchyRepIci_decimalRepIci h.isContinuousMap

/-- The unsigned naive decimal representation `decimalRepIci` and the restricted Cauchy
representation `cauchyRepIci` on $[0, \infty)$ are *not* continuously equivalent
(`Weihrauch.Representation.Equiv`, i.e. $\rho_{10} \not\equiv_t \rho_C|_{[0, \infty)}$). -/
theorem not_equiv_decimalRepIci_cauchyRepIci :
    ¬ decimalRepIci.Equiv cauchyRepIci :=
  fun h ↦ not_isContinuousMap_id_cauchyRepIci_decimalRepIci
    (Representation.equiv_iff_isContinuousMap.mp h).2

/-- The unsigned naive decimal representation `decimalRepIci` and the restricted Cauchy
representation `cauchyRepIci` on $[0, \infty)$ are *not* computably equivalent. -/
theorem not_computablyEquiv_decimalRepIci_cauchyRepIci :
    ¬ decimalRepIci.ComputablyEquiv cauchyRepIci :=
  fun h ↦ not_isComputableMap_id_cauchyRepIci_decimalRepIci
    (Representation.computablyEquiv_iff.mp h).2

end DecimalRepresentation

end Computability
