module

public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import Mathlib.RingTheory.Artinian.Defs

import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Goldie's Theorems and Weak Injectivity of Nonsingular Modules

This module establishes Goldie's Left and Right Ore Theorems, Goldie's First Theorem (characterizing
semiprime left Goldie rings as the orders in semisimple Artinian classical left quotient rings),
Goldie's Second Theorem (characterizing prime left Goldie rings as the orders in simple Artinian
matrix rings over division rings via the Wedderburn–Artin theorem), the unique
`GoldieQuotient`-module structure on nonsingular Baer modules, and the
López-Permouth–Rizvi–Yousif theorem proving weak injectivity of nonsingular modules over two-sided
semiprime Goldie rings via `TauCeti.IsInjectiveEnvelope` and `TauCeti.exists_isInjectiveEnvelope`.

## Main declarations

- `IsSemiprimeRing.satisfiesLeftOre_nonZeroDivisors`,
  `IsSemiprimeRing.satisfiesRightOre_nonZeroDivisors`, `IsSemiprimeRing.oreSetLeftGoldie`,
  `IsSemiprimeRing.isRightOreLocalization_goldieQuotient`: Goldie's Left and Right Ore Theorems.
- `IsSemiprimeRing.isSemisimpleRing_goldieQuotient`,
  `IsSemiprimeRing.isArtinianRing_goldieQuotient`,
  `isSemiprimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization`,
  `isSemiprimeRing_and_isLeftGoldieRing_iff_exists_isLeftOreLocalization`: Goldie's First Theorem.
- `IsPrimeRing.isSimpleRing_and_isArtinianRing_goldieQuotient`,
  `isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization`,
  `isPrimeRing_and_isLeftGoldieRing_iff_exists_isLeftOreLocalization`,
  `IsPrimeRing.exists_ringEquiv_matrix_divisionRing_goldieQuotient`: Goldie's Second Theorem and
  Wedderburn–Artin matrix isomorphism $Q(R) \simeq+* M_n(D)$ ($n > 0$, `DivisionRing D`).
- `Module.IsNonsingular.bijective_smul_of_baer`, `Module.IsNonsingular.moduleGoldieQuotient`,
  `Module.IsNonsingular.numeratorRingHom_smul`, `Module.IsNonsingular.moduleGoldieQuotient_unique`:
  unique `GoldieQuotient`-module structure extending `Module R E` on nonsingular Baer modules.
- `Module.IsNonsingular.exists_aut_map_le_range_of_isInjectiveEnvelope`,
  `Module.IsNonsingular.exists_submodule_le_and_equiv_of_isInjectiveEnvelope`,
  `Module.IsNonsingular.exists_isInjectiveEnvelope_and_weaklyInjective`,
  `Module.IsNonsingular.exists_aut_op_map_le_range_of_isInjectiveEnvelope`,
  `Module.IsNonsingular.exists_submodule_op_le_and_equiv_of_isInjectiveEnvelope`,
  `Module.IsNonsingular.exists_isInjectiveEnvelope_op_and_weaklyInjective`: weak injectivity of
  nonsingular left and right modules over two-sided semiprime Goldie rings.

## References

* Simion Breaz, Yiqiang Zhou, *When is every non central-unit a sum of two nilpotents?*,
  arXiv:2101.05449 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators nonZeroDivisors

private lemma torsionOf_eq_bot_of_mem_nonZeroDivisors {R : Type*} [Ring R] {s : R} (hs : s ∈ R⁰) :
    Ideal.torsionOf R R s = ⊥ := by
  rw [eq_bot_iff]; intro r hr; rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at hr
  exact (Submodule.mem_bot R).mpr ((mem_nonZeroDivisors_iff.mp hs).2 r hr)

section GoldiesTheorems

universe u

variable {R : Type u} [Ring R]

/-- **Goldie's Left Ore Theorem.** In any semiprime left Goldie ring $R$, the regular submonoid
$R^0$ satisfies `OreLocalization.SatisfiesLeftOre`. -/
theorem IsSemiprimeRing.satisfiesLeftOre_nonZeroDivisors
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) : OreLocalization.SatisfiesLeftOre R⁰ := by
  rw [OreLocalization.satisfiesLeftOre_iff]
  intro a s
  obtain ⟨c, hc_mem, hc0⟩ := (hsp.isEssential_iff_exists_mem_nonZeroDivisors hG).mp
    ((isEssential_span_singleton_of_torsionOf_eq_bot hG.hasFiniteGoldieDim
      (torsionOf_eq_bot_of_mem_nonZeroDivisors s.property)).comap (LinearMap.mulRight R a))
  rcases Submodule.mem_span_singleton.mp hc_mem with ⟨a', ha'⟩
  exact ⟨a', ⟨c, hc0⟩, by simpa [smul_eq_mul] using ha'.symm⟩

/-- **Goldie's Right Ore Theorem.** In any semiprime right Goldie ring $R$, the regular submonoid
$R^0$ satisfies `OreLocalization.SatisfiesRightOre`. -/
theorem IsSemiprimeRing.satisfiesRightOre_nonZeroDivisors
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) :
    OreLocalization.SatisfiesRightOre R⁰ :=
  OreLocalization.satisfiesRightOre_nonZeroDivisors_iff_satisfiesLeftOre_op.mpr <|
    (isSemiprimeRing_mulOpposite_iff.mpr hsp).satisfiesLeftOre_nonZeroDivisors
      (isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp hG)

/-- Canonical `OreLocalization.OreSet` structure on $R^0$ for any semiprime left Goldie ring $R$. -/
@[instance_reducible]
noncomputable def IsSemiprimeRing.oreSetLeftGoldie
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) : OreLocalization.OreSet R⁰ :=
  OreLocalization.oreSetOfRegularAndLeftOre
    (OreLocalization.isRegularSubmonoid_iff.mpr le_rfl)
    (hsp.satisfiesLeftOre_nonZeroDivisors hG)

/-- Over a semiprime right Goldie ring $R$ equipped with `[OreLocalization.OreSet R⁰]`,
`OreLocalization.numeratorRingHom` into `GoldieQuotient R` is simultaneously a right Ore
localization at $R^0$. -/
theorem IsSemiprimeRing.isRightOreLocalization_goldieQuotient [OreLocalization.OreSet R⁰]
    (hsp : IsSemiprimeRing R) (hG : IsRightGoldieRing R) :
    OreLocalization.IsRightOreLocalization R⁰
      (OreLocalization.numeratorRingHom : R →+* GoldieQuotient R) :=
  GoldieQuotient.isRightOreLocalization_numeratorRingHom (hsp.satisfiesRightOre_nonZeroDivisors hG)

/-- Restriction of a left ideal $E$ of `GoldieQuotient R` along `OreLocalization.numeratorRingHom`
to a left ideal of $R$. -/
def GoldieQuotient.comapLeftIdeal [OreLocalization.OreSet R⁰]
    (E : Submodule (GoldieQuotient R) (GoldieQuotient R)) : Submodule R R where
  carrier := {r : R | (OreLocalization.numeratorRingHom r : GoldieQuotient R) ∈ E}
  add_mem' {x y} hx hy := by
    change (OreLocalization.numeratorRingHom (x + y) : GoldieQuotient R) ∈ E
    rw [map_add]; exact E.add_mem hx hy
  zero_mem' := by
    change (OreLocalization.numeratorRingHom 0 : GoldieQuotient R) ∈ E
    rw [map_zero]; exact E.zero_mem
  smul_mem' a {r} hr := by
    change (OreLocalization.numeratorRingHom (a * r) : GoldieQuotient R) ∈ E
    rw [map_mul]; exact E.smul_mem (OreLocalization.numeratorRingHom a) hr

/-- Carrier characterization of `GoldieQuotient.comapLeftIdeal`. -/
lemma GoldieQuotient.comapLeftIdeal_def [OreLocalization.OreSet R⁰]
    (E : Submodule (GoldieQuotient R) (GoldieQuotient R)) :
    (GoldieQuotient.comapLeftIdeal E : Set R) =
      {r : R | (OreLocalization.numeratorRingHom r : GoldieQuotient R) ∈ E} := rfl

/-- Membership characterization for `GoldieQuotient.comapLeftIdeal`. -/
@[simp, grind =]
theorem GoldieQuotient.mem_comapLeftIdeal_iff [OreLocalization.OreSet R⁰]
    {E : Submodule (GoldieQuotient R) (GoldieQuotient R)} {r : R} :
    r ∈ GoldieQuotient.comapLeftIdeal E ↔
      (OreLocalization.numeratorRingHom r : GoldieQuotient R) ∈ E := Iff.rfl

/-- Every submodule $L$ of a module $M$ over a ring $Q$ admits a relative complement $K \le M$ such
that $L \sqcap K = \bot$ and $L \sqcup K$ is essential (`TauCeti.IsEssential`) in $M$. -/
theorem Submodule.exists_inf_eq_bot_and_isEssential_sup {Q M : Type*} [Ring Q] [AddCommGroup M]
    [Module Q M] (L : Submodule Q M) :
    ∃ K : Submodule Q M, L ⊓ K = ⊥ ∧ TauCeti.IsEssential (L ⊔ K) := by
  obtain ⟨K, -, hK⟩ := zorn_le_nonempty₀ {K : Submodule Q M | Disjoint L K}
    (fun c hcS hc y hy ↦
      ⟨sSup c, hc.directedOn.disjoint_sSup_right.mpr fun _ hN ↦ hcS hN, fun z hz ↦ le_sSup hz⟩)
    ⊥ disjoint_bot_right
  refine ⟨K, disjoint_iff.mp hK.prop, TauCeti.isEssential_iff.mpr fun N hN ↦ ?_⟩
  rw [eq_bot_iff]; intro x hxN
  have hK_eq : K = (K ⊔ N) := hK.eq_of_le (by
    change Disjoint L (K ⊔ N)
    rw [disjoint_iff, eq_bot_iff]; intro y ⟨hyL, hyKN⟩
    rcases Submodule.mem_sup.mp hyKN with ⟨k, hk, n, hn, rfl⟩
    have hn_mem : n ∈ (L ⊔ K) ⊓ N := ⟨by
      simpa [sub_eq_add_neg] using (L ⊔ K).sub_mem
        ((le_sup_left : L ≤ L ⊔ K) hyL) ((le_sup_right : K ≤ L ⊔ K) hk), hn⟩
    rw [hN, Submodule.mem_bot] at hn_mem; subst hn_mem; rw [add_zero] at hyL ⊢
    exact disjoint_iff.mp hK.prop ▸ ⟨hyL, hk⟩) le_sup_left
  have hxK : x ∈ K := hK_eq.symm ▸ (le_sup_right : N ≤ K ⊔ N) hxN
  have hx0 : x ∈ (L ⊔ K) ⊓ N := ⟨(le_sup_right : K ≤ L ⊔ K) hxK, hxN⟩
  rwa [hN] at hx0

/-- **Goldie's First Theorem (forward direction).** For any semiprime left Goldie ring $R$ equipped
with `[OreLocalization.OreSet R⁰]`, `GoldieQuotient R` is a semisimple ring (`IsSemisimpleRing`). -/
theorem IsSemiprimeRing.isSemisimpleRing_goldieQuotient [OreLocalization.OreSet R⁰]
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    IsSemisimpleRing (GoldieQuotient R) := by
  have hess_top : ∀ E : Submodule (GoldieQuotient R) (GoldieQuotient R),
      TauCeti.IsEssential E → E = ⊤ := fun E hE ↦ by
    let I := GoldieQuotient.comapLeftIdeal E
    have hI : TauCeti.IsEssential I := by
      rw [TauCeti.isEssential_iff_forall_exists_smul]; intro r hr0
      obtain ⟨q, hqE, hqr0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hE)
        (OreLocalization.numeratorRingHom r)
        (GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hr0)
      induction q using OreLocalization.ind with | _ a s =>
      have hsa : (OreLocalization.numeratorRingHom (s : R) : GoldieQuotient R) •
          ((a /ₒ s : GoldieQuotient R) • (OreLocalization.numeratorRingHom r : GoldieQuotient R)) =
          (OreLocalization.numeratorRingHom (a * r) : GoldieQuotient R) := by
        simp only [smul_eq_mul, ← mul_assoc, GoldieQuotient.numeratorRingHom_mul_oreDiv, map_mul]
      have harE : a • r ∈ I := by
        rw [smul_eq_mul, GoldieQuotient.mem_comapLeftIdeal_iff, ← hsa]
        exact E.smul_mem _ hqE
      refine ⟨a, harE, fun h0 ↦ hqr0 ?_⟩
      have hu : IsUnit (OreLocalization.numeratorRingHom (s : R) : GoldieQuotient R) :=
        GoldieQuotient.isLeftOreLocalization_numeratorRingHom.isUnit s
      rw [smul_eq_mul] at h0; rw [h0, map_zero] at hsa
      exact hu.mul_right_eq_zero.mp hsa
    obtain ⟨c, hcI, hc0⟩ := (hsp.isEssential_iff_exists_mem_nonZeroDivisors hG).mp hI
    rw [GoldieQuotient.mem_comapLeftIdeal_iff] at hcI
    have h1 : (1 : GoldieQuotient R) ∈ E :=
      (Units.inv_mul (OreLocalization.numeratorUnit ⟨c, hc0⟩)) ▸ E.smul_mem _ hcI
    exact top_unique fun q _ ↦ by simpa using E.smul_mem q h1
  refine (isSemisimpleModule_iff _ _).mpr ⟨fun L ↦ ?_⟩
  obtain ⟨K, hbot, hess⟩ := Submodule.exists_inf_eq_bot_and_isEssential_sup L
  exact ⟨K, disjoint_iff.mpr hbot, codisjoint_iff.mpr (hess_top _ hess)⟩

/-- For any semiprime left Goldie ring $R$ equipped with `[OreLocalization.OreSet R⁰]`, its
classical left quotient ring `GoldieQuotient R` is left Artinian (`IsArtinianRing`). -/
theorem IsSemiprimeRing.isArtinianRing_goldieQuotient [OreLocalization.OreSet R⁰]
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) :
    IsArtinianRing (GoldieQuotient R) := by
  have : IsSemisimpleRing (GoldieQuotient R) := hsp.isSemisimpleRing_goldieQuotient hG
  infer_instance

/-- The principal two-sided left ideal $R a R \le {}_R R$ generated by $\{a r \mid r \in R\}$. -/
def Ring.rightMulSpan (a : R) : Submodule R R :=
  Submodule.span R (Set.range fun r : R ↦ a * r)

/-- Definitional unfolding of `Ring.rightMulSpan`. -/
lemma Ring.rightMulSpan_def (a : R) :
    Ring.rightMulSpan a = Submodule.span R (Set.range fun r : R ↦ a * r) := rfl

/-- `Ring.rightMulSpan a` is closed under right multiplication in $R$. -/
theorem Ring.mul_mem_rightMulSpan {a x : R} (hx : x ∈ Ring.rightMulSpan a) (r : R) :
    x * r ∈ Ring.rightMulSpan a := by
  rw [Ring.rightMulSpan_def] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨u, rfl⟩; exact Submodule.subset_span ⟨u * r, (mul_assoc a u r).symm⟩
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ c ih

/-- In a left Ore localization $h : R \to Q$ at $R^0$, every element in the left $Q$-span of $h(U)$
for a left ideal $U \le {}_R R$ clears into $h(U)$ under left multiplication by some $s \in R^0$. -/
theorem OreLocalization.IsLeftOreLocalization.exists_mul_mem_of_mem_span_image {Q : Type*}
    [Ring Q] {h : R →+* Q} (hh : OreLocalization.IsLeftOreLocalization R⁰ h)
    (U : Submodule R R) {q : Q} (hq : q ∈ Submodule.span Q (h '' (U : Set R))) :
    ∃ s : R⁰, ∃ u ∈ U, h s * q = h u := by
  induction hq using Submodule.span_induction with
  | mem y hy => rcases hy with ⟨u, hu, rfl⟩; exact ⟨1, u, hu, by simp⟩
  | zero => exact ⟨1, 0, U.zero_mem, by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨s₁, u₁, hu₁, hx⟩; rcases ihy with ⟨s₂, u₂, hu₂, hy⟩
    obtain ⟨u_s₁, hs₁⟩ := hh.isUnit s₁; obtain ⟨u_s₂, hs₂⟩ := hh.isUnit s₂
    obtain ⟨s, c, hc⟩ := hh.exists_common_left_denom ![↑u_s₁⁻¹, ↑u_s₂⁻¹]
    have hc0 : h (c 0) * h s₁ = h s := by rw [← hs₁, ← hc 0]; simp
    have hc1 : h (c 1) * h s₂ = h s := by rw [← hs₂, ← hc 1]; simp
    refine ⟨s, c 0 • u₁ + c 1 • u₂, U.add_mem (U.smul_mem _ hu₁) (U.smul_mem _ hu₂), ?_⟩
    calc h s * (x + y) = (h s * x) + (h s * y) := mul_add _ _ _
      _ = h (c 0) * (h s₁ * x) + h (c 1) * (h s₂ * y) :=
          congr_arg₂ (· + ·) (by rw [← hc0, mul_assoc]) (by rw [← hc1, mul_assoc])
      _ = h (c 0 • u₁ + c 1 • u₂) := by rw [hx, hy, ← map_mul, ← map_mul, ← map_add]; rfl
  | smul c x _ ihx =>
    rcases ihx with ⟨s₁, u₁, hu₁, hx⟩; obtain ⟨u_s₁, hs₁⟩ := hh.isUnit s₁
    obtain ⟨a, s₂, hcs⟩ := hh.exists_mul_eq (c * ↑u_s₁⁻¹)
    refine ⟨s₂, a • u₁, U.smul_mem a hu₁, ?_⟩
    calc h s₂ * (c • x) = (h s₂ * (c * ↑u_s₁⁻¹)) * (u_s₁ * x) := by simp [smul_eq_mul, mul_assoc]
      _ = h (a • u₁) := by rw [hcs, hs₁, hx, ← map_mul]; rfl

/-- In an Artinian left Ore localization $h : R \to Q$ at $R^0$, if a left ideal $J \le {}_R R$ is
closed under right multiplication in $R$, then $Q \cdot h(J)$ is closed under right multiplication
in $Q$. -/
theorem OreLocalization.IsLeftOreLocalization.mul_mem_span_image_of_isArtinianRing {Q : Type*}
    [Ring Q] [IsArtinianRing Q] {h : R →+* Q} (hh : OreLocalization.IsLeftOreLocalization R⁰ h)
    {J : Submodule R R} (hJ_right : ∀ x ∈ J, ∀ r : R, x * r ∈ J) :
    ∀ w ∈ Submodule.span Q (h '' (J : Set R)), ∀ q : Q,
      w * q ∈ Submodule.span Q (h '' (J : Set R)) := by
  let W : Submodule Q Q := Submodule.span Q (h '' (J : Set R))
  have hW_R : ∀ w ∈ W, ∀ r : R, w * h r ∈ W := fun w hw r ↦ by
    obtain ⟨s, x, hxJ, hsw⟩ := hh.exists_mul_mem_of_mem_span_image J hw
    obtain ⟨u_s, hs⟩ := hh.isUnit s
    have hmem : h (x * r) ∈ W := Submodule.subset_span ⟨x * r, hJ_right x hxJ r, rfl⟩
    have heq : w * h r = (↑u_s⁻¹ : Q) • h (x * r) := u_s.isUnit.mul_left_cancel (by
      calc (u_s : Q) * (w * h r) = (h s * w) * h r := by rw [hs, mul_assoc]
        _ = h (x * r) := by rw [hsw, map_mul]
        _ = (u_s : Q) * ((↑u_s⁻¹ : Q) • h (x * r)) := by
            rw [smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul])
    exact heq ▸ W.smul_mem _ hmem
  have hW_inv : ∀ t : R⁰, ∀ w ∈ W, ∀ u : Qˣ, (u : Q) = h t → w * ↑u⁻¹ ∈ W := fun t w hw u hu ↦ by
    let chain : ℕ →o (Submodule Q Q)ᵒᵈ :=
      { toFun := fun k ↦ OrderDual.toDual (W.map (LinearMap.mulRight Q ((u : Q) ^ k)))
        monotone' := fun k m hkm ↦ by
          change W.map (LinearMap.mulRight Q ((u : Q) ^ m)) ≤
            W.map (LinearMap.mulRight Q ((u : Q) ^ k))
          rintro _ ⟨z, hzW, rfl⟩; refine ⟨z * (u : Q) ^ (m - k), ?_, ?_⟩
          · rw [hu, ← map_pow]; exact hW_R z hzW ((t : R) ^ (m - k))
          · simp only [LinearMap.mulRight_apply, mul_assoc, ← pow_add, Nat.sub_add_cancel hkm] }
    obtain ⟨m, hm⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp
      (inferInstance : IsArtinian Q Q)) chain
    have heq : W.map (LinearMap.mulRight Q ((u : Q) ^ m)) =
        W.map (LinearMap.mulRight Q ((u : Q) ^ (m + 1))) :=
      congr_arg OrderDual.ofDual (hm (m + 1) (Nat.le_succ m))
    have hwm : w * (u : Q) ^ m ∈ W.map (LinearMap.mulRight Q ((u : Q) ^ (m + 1))) := by
      rw [← heq]; exact ⟨w, hw, rfl⟩
    rcases hwm with ⟨v, hvW, hvw⟩
    have hwv : w * ↑u⁻¹ = v := (u ^ (m + 1)).isUnit.mul_right_cancel (by
      simp only [Units.val_pow_eq_pow_val]
      calc (w * ↑u⁻¹) * (u : Q) ^ (m + 1) = (w * (↑u⁻¹ * u)) * (u : Q) ^ m := by
            rw [pow_succ', ← mul_assoc, mul_assoc w]
        _ = v * (u : Q) ^ (m + 1) := by rw [Units.inv_mul, mul_one]; exact hvw.symm)
    exact hwv ▸ hvW
  intro w hw q; obtain ⟨a, s, hsq⟩ := hh.exists_mul_eq q; obtain ⟨u_s, hs⟩ := hh.isUnit s
  have hq_eq : q = ↑u_s⁻¹ * h a := u_s.isUnit.mul_left_cancel (by
    rw [← mul_assoc, Units.mul_inv, one_mul, hs, hsq])
  rw [hq_eq, ← mul_assoc]
  exact hW_R _ (hW_inv s w hw u_s hs) a

/-- **Goldie's First Theorem (converse).** Any ring $R$ admitting a semisimple left Ore localization
at $R^0$ is a semiprime left Goldie ring. -/
theorem isSemiprimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] {h : R →+* Q} (hh : OreLocalization.IsLeftOreLocalization R⁰ h) :
    IsSemiprimeRing R ∧ IsLeftGoldieRing R := by
  have hdim : Module.HasFiniteGoldieDim R R := by
    rw [Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot]
    rintro ⟨U, hU_ne, hU_disj⟩
    let V : ℕ → Submodule Q Q := fun n ↦ Submodule.span Q (h '' (U n : Set R))
    refine (Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp
      (Module.hasFiniteGoldieDim_of_isNoetherian (R := Q) (M := Q))) ⟨V, fun n h0 ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨u, huU, hu0⟩ := (Submodule.ne_bot_iff _).mp (hU_ne n)
      have hhu : h u ∈ (⊥ : Submodule Q Q) := h0 ▸ Submodule.subset_span ⟨u, huU, rfl⟩
      exact hu0 (hh.injective (by rw [(Submodule.mem_bot Q).mp hhu, map_zero]))
    · rw [eq_bot_iff]; intro q ⟨hqV, hqSup⟩
      obtain ⟨s₀, u₀, hu₀, hsu₀⟩ := hh.exists_mul_mem_of_mem_span_image (U n) hqV
      obtain ⟨v, hvV, hqv⟩ := Submodule.exists_sum_range_of_mem_biSup_lt V hqSup
      choose sv uv huv hsv using fun k (hk : k < n) ↦
        hh.exists_mul_mem_of_mem_span_image (U k) (hvV k hk)
      obtain ⟨u₀_u, hu₀_u⟩ := hh.isUnit s₀
      choose u_sv hu_sv using fun i : Fin n ↦ hh.isUnit (sv i.val i.isLt)
      let den : Fin (n + 1) → Q := Fin.snoc (fun i : Fin n ↦ ↑(u_sv i)⁻¹) ↑u₀_u⁻¹
      obtain ⟨s, c, hc⟩ := hh.exists_common_left_denom den
      have hc_last : h (c (Fin.last n)) * h s₀ = h s := by
        have h1 := hc (Fin.last n); simp only [den, Fin.snoc_last] at h1
        rw [← h1, ← hu₀_u, mul_assoc, Units.inv_mul, mul_one]
      have hcu₀ : h (c (Fin.last n) • u₀) = h s * q := by
        rw [smul_eq_mul, map_mul, ← hsu₀, ← mul_assoc, hc_last]
      have hcsum : h (∑ i : Fin n, c i.castSucc • uv i.val i.isLt) = h s * q := by
        rw [hqv, Finset.mul_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := hc i.castSucc; simp only [den, Fin.snoc_castSucc] at hi
        have hci : h (c i.castSucc) * h (sv i.val i.isLt) = h s := by
          rw [← hi, ← hu_sv i, mul_assoc, Units.inv_mul, mul_one]
        rw [smul_eq_mul, map_mul, ← hsv i.val i.isLt, ← mul_assoc, hci]
      have heq_R := hh.injective (hcu₀.trans hcsum.symm)
      have hmem_inf : c (Fin.last n) • u₀ ∈ U n ⊓ (⨆ k < n, U k) :=
        ⟨(U n).smul_mem _ hu₀, heq_R ▸ Submodule.sum_mem _ fun i _ ↦
          (le_iSup₂ (f :=
              fun k (_ : k < n) ↦ U k) i.val i.isLt) ((U i.val).smul_mem _ (huv i.val i.isLt))⟩
      have h0 : c (Fin.last n) • u₀ = 0 := (Submodule.mem_bot R).mp (hU_disj n ▸ hmem_inf)
      exact (Submodule.mem_bot Q).mpr
        ((hh.isUnit s).mul_right_eq_zero.mp (by rw [← hcu₀, h0, map_zero]))
  have hacc : HasLeftAnnihilatorACC R := by
    let emb : {I : Submodule R R // IsLeftAnnihilatorIdeal R I} ↪o Submodule Q Q :=
      OrderEmbedding.ofMapLEIff
        (fun I ↦
          { carrier := {q : Q | ∀ x ∈ Ring.rightAnnihilator (I.val : Set R), q * h x = 0}
            add_mem' := fun ha hb x hx ↦ by rw [add_mul, ha x hx, hb x hx, add_zero]
            zero_mem' := fun _ _ ↦ zero_mul _
            smul_mem' := fun c q hq x hx ↦ by rw [smul_eq_mul, mul_assoc, hq x hx, mul_zero] })
        fun I₁ I₂ ↦ ⟨fun hle r hr ↦ by
          rw [← isLeftAnnihilatorIdeal_iff_eq_leftAnnihilator_rightAnnihilator.mp I₂.property]
          rw [Ring.mem_leftAnnihilator]; intro x hx
          have hhr : ∀ y ∈ Ring.rightAnnihilator (I₁.val : Set R), h r * h y = 0 := fun y hy ↦ by
            rw [← map_mul, Ring.mem_rightAnnihilator.mp hy r hr, map_zero]
          exact hh.injective (by rw [map_mul, hle hhr x hx, map_zero]),
          fun hle q hq x hx ↦ hq x (Ring.rightAnnihilator_anti hle hx)⟩
    rw [hasLeftAnnihilatorACC_iff]
    exact emb.dual.wellFoundedLT
  have hsp : IsSemiprimeRing R := isSemiprimeRing_iff_forall_mul_mul_eq_zero.mpr fun a ha ↦ by
    have hauJ : ∀ y ∈ Ring.rightMulSpan a, ∀ u : R, (a * u) * y = 0 := fun y hy ↦ by
      rw [Ring.rightMulSpan_def] at hy
      induction hy using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with ⟨v, rfl⟩; intro u
        calc (a * u) * (a * v) = (a * u * a) * v := by simp [mul_assoc]
          _ = 0 := by rw [ha u, zero_mul]
      | zero => intro _; simp
      | add _ _ _ _ ih1 ih2 => intro u; rw [mul_add, ih1 u, ih2 u, add_zero]
      | smul c w _ ih => intro u; simpa [smul_eq_mul, mul_assoc] using ih (u * c)
    have hJ_sq : ∀ x ∈ Ring.rightMulSpan a, ∀ y ∈ Ring.rightMulSpan a, x * y = 0 :=
      fun x hx y hy ↦ by
        rw [Ring.rightMulSpan_def] at hx
        induction hx using Submodule.span_induction with
        | mem _ hm => rcases hm with ⟨u, rfl⟩; exact hauJ y hy u
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [add_mul, ih1, ih2, add_zero]
        | smul c _ _ ih => rw [smul_eq_mul, mul_assoc, ih, mul_zero]
    let W : Submodule Q Q := Submodule.span Q (h '' (Ring.rightMulSpan a : Set R))
    obtain ⟨e, he_idem, hWe⟩ := IsSemisimpleRing.ideal_eq_span_idempotent W
    have heW : e ∈ W := hWe ▸ Ideal.mem_span_singleton_self e
    obtain ⟨s, x, hxJ, hse⟩ := hh.exists_mul_mem_of_mem_span_image (Ring.rightMulSpan a) heW
    obtain ⟨u_s, hs⟩ := hh.isUnit s
    have he_inv : e * ↑u_s⁻¹ ∈ W :=
      hh.mul_mem_span_image_of_isArtinianRing
        (fun _ hx r ↦ Ring.mul_mem_rightMulSpan hx r) e heW ↑u_s⁻¹
    obtain ⟨t, y, hyJ, hte⟩ := hh.exists_mul_mem_of_mem_span_image (Ring.rightMulSpan a) he_inv
    have hte0 : h t * e = 0 := by
      calc h t * e = h t * (e * e) := by rw [he_idem.eq]
        _ = (h t * (e * ↑u_s⁻¹)) * (u_s * e) := by simp [mul_assoc]
        _ = h (y * x) := by rw [hte, hs, hse, ← map_mul]
        _ = 0 := by rw [hJ_sq y hyJ x hxJ, map_zero]
    have he0 : e = 0 := (hh.isUnit t).mul_right_eq_zero.mp hte0
    have haJ : a ∈ Ring.rightMulSpan a := by
      rw [Ring.rightMulSpan_def]; exact Submodule.subset_span ⟨1, mul_one a⟩
    have haW : h a ∈ W := Submodule.subset_span ⟨a, haJ, rfl⟩
    rw [hWe, he0, Ideal.span_singleton_zero, Submodule.mem_bot] at haW
    exact hh.injective (by rw [haW, map_zero])
  exact ⟨hsp, (isLeftGoldieRing_iff R).mpr ⟨hdim, hacc⟩⟩

/-- **Goldie's First Theorem.** A ring $R$ is a semiprime left Goldie ring if and only if $R$ admits
a left Ore localization $h : R \to Q$ at $R^0$ with $Q$ semisimple (hence left and right
Artinian). -/
theorem isSemiprimeRing_and_isLeftGoldieRing_iff_exists_isLeftOreLocalization :
    IsSemiprimeRing R ∧ IsLeftGoldieRing R ↔
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsLeftOreLocalization R⁰ h ∧ IsSemisimpleRing Q := by
  refine ⟨fun ⟨hsp, hG⟩ ↦ ?_, fun ⟨Q, _, h, hh, _⟩ ↦
    isSemiprimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization hh⟩
  let _ : OreLocalization.OreSet R⁰ := hsp.oreSetLeftGoldie hG
  exact ⟨GoldieQuotient R, inferInstance, OreLocalization.numeratorRingHom,
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom,
    hsp.isSemisimpleRing_goldieQuotient hG⟩

/-- **Goldie's Second Theorem (forward direction).** For any prime left Goldie ring $R$ equipped
with `[OreLocalization.OreSet R⁰]`, `GoldieQuotient R` is a simple Artinian ring. -/
theorem IsPrimeRing.isSimpleRing_and_isArtinianRing_goldieQuotient [OreLocalization.OreSet R⁰]
    (hp : IsPrimeRing R) (hG : IsLeftGoldieRing R) :
    IsSimpleRing (GoldieQuotient R) ∧ IsArtinianRing (GoldieQuotient R) := by
  have _ : IsPrimeRing R := hp
  have _ : IsSemisimpleRing (GoldieQuotient R) :=
    (IsPrimeRing.toIsSemiprimeRing (R := R)).isSemisimpleRing_goldieQuotient hG
  have _ : Nontrivial (GoldieQuotient R) :=
    (GoldieQuotient.numeratorRingHom_injective (R := R)).nontrivial
  refine ⟨isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI ↦ ?_⟩, inferInstance⟩
  rw [or_iff_not_imp_left]; intro hI_ne
  obtain ⟨q₀, hq₀I, hq₀0⟩ := (Submodule.ne_bot_iff _).mp hI_ne
  induction q₀ using OreLocalization.ind with | _ a₀ s₀ =>
  have ha₀I : (OreLocalization.numeratorRingHom a₀ : GoldieQuotient R) ∈ I := by
    have := I.smul_mem (OreLocalization.numeratorRingHom (s₀ : R)) hq₀I
    simpa [smul_eq_mul, GoldieQuotient.numeratorRingHom_mul_oreDiv] using this
  have ha₀0 : a₀ ≠ 0 := fun h0 ↦ hq₀0 (by simp [h0])
  let J := GoldieQuotient.comapLeftIdeal I
  have hJ_ess : TauCeti.IsEssential J := TauCeti.isEssential_iff.mpr fun L hJL ↦ by
    rw [eq_bot_iff]; intro x hxL
    have harx : ∀ r : R, a₀ * r * x = 0 := fun r ↦ by
      have hm1 : a₀ * r * x ∈ J := by
        rw [GoldieQuotient.mem_comapLeftIdeal_iff, map_mul, map_mul]
        exact I.mul_mem_right _ (I.mul_mem_right _ ha₀I)
      exact (Submodule.mem_bot R).mp (hJL ▸ ⟨hm1, L.smul_mem (a₀ * r) hxL⟩)
    exact (Submodule.mem_bot R).mpr ((hp.eq_zero_or_eq_zero harx).resolve_left ha₀0)
  obtain ⟨c, hcJ, hc0⟩ :=
    ((IsPrimeRing.toIsSemiprimeRing (R := R)).isEssential_iff_exists_mem_nonZeroDivisors hG).mp
      hJ_ess
  rw [GoldieQuotient.mem_comapLeftIdeal_iff] at hcJ
  have h1 : (1 : GoldieQuotient R) ∈ I :=
    (Units.inv_mul (OreLocalization.numeratorUnit ⟨c, hc0⟩)) ▸ I.smul_mem _ hcJ
  exact top_unique fun q _ ↦ by simpa using I.smul_mem q h1

/-- **Goldie's Second Theorem (converse).** Any ring $R$ admitting a simple Artinian left Ore
localization at $R^0$ is a prime left Goldie ring. -/
theorem isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization {Q : Type*} [Ring Q]
    [IsSimpleRing Q] [IsArtinianRing Q] {h : R →+* Q}
    (hh : OreLocalization.IsLeftOreLocalization R⁰ h) :
    IsPrimeRing R ∧ IsLeftGoldieRing R := by
  have ⟨_, hG⟩ := isSemiprimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization hh
  have hnt : Nontrivial R := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact one_ne_zero (by rw [← map_one h, Subsingleton.elim (1 : R) 0, map_zero] : (1 : Q) = 0)
  refine ⟨isPrimeRing_iff_forall_mul_mul_eq_zero.mpr ⟨hnt, fun a b hab ↦ ?_⟩, hG⟩
  rw [or_iff_not_imp_left]; intro ha0
  have hJb : ∀ x ∈ Ring.rightMulSpan a, x * b = 0 := fun x hx ↦ by
    rw [Ring.rightMulSpan_def] at hx
    induction hx using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨r, rfl⟩; exact hab r
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [add_mul, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [smul_eq_mul, mul_assoc, ih, mul_zero]
  let W : Ideal Q := Submodule.span Q (h '' (Ring.rightMulSpan a : Set R))
  have hW_two : W.IsTwoSided := ⟨fun {w} q hw ↦
    hh.mul_mem_span_image_of_isArtinianRing (fun _ hx r ↦ Ring.mul_mem_rightMulSpan hx r) w hw q⟩
  have hW_ne : W ≠ ⊥ := fun h0 ↦ ha0 <| hh.injective <| by
    have haJ : a ∈ Ring.rightMulSpan a := by
      rw [Ring.rightMulSpan_def]; exact Submodule.subset_span ⟨1, mul_one a⟩
    have hha : h a ∈ (⊥ : Submodule Q Q) := h0 ▸ Submodule.subset_span ⟨a, haJ, rfl⟩
    rw [(Submodule.mem_bot Q).mp hha, map_zero]
  have hW_top : W = ⊤ :=
    ((isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing Q›).2 W hW_two).resolve_left hW_ne
  obtain ⟨s, x, hxJ, hs1⟩ :=
    hh.exists_mul_mem_of_mem_span_image (Ring.rightMulSpan a) (hW_top ▸ Submodule.mem_top)
  rw [mul_one] at hs1
  exact (mem_nonZeroDivisors_iff.mp s.property).1 b (by rw [hh.injective hs1]; exact hJb x hxJ)

/-- **Goldie's Second Theorem.** A ring $R$ is a prime left Goldie ring if and only if $R$ admits a
left Ore localization $h : R \to Q$ at $R^0$ such that $Q$ is a simple Artinian ring. -/
theorem isPrimeRing_and_isLeftGoldieRing_iff_exists_isLeftOreLocalization :
    IsPrimeRing R ∧ IsLeftGoldieRing R ↔
      ∃ (Q : Type u) (_ : Ring Q) (h : R →+* Q),
        OreLocalization.IsLeftOreLocalization R⁰ h ∧ IsSimpleRing Q ∧ IsArtinianRing Q := by
  refine ⟨fun ⟨hp, hG⟩ ↦ ?_, fun ⟨Q, _, h, hh, _, _⟩ ↦
    isPrimeRing_and_isLeftGoldieRing_of_isLeftOreLocalization hh⟩
  have _ : IsPrimeRing R := hp
  let _ : OreLocalization.OreSet R⁰ := (IsPrimeRing.toIsSemiprimeRing (R := R)).oreSetLeftGoldie hG
  exact ⟨GoldieQuotient R, inferInstance, OreLocalization.numeratorRingHom,
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom,
    hp.isSimpleRing_and_isArtinianRing_goldieQuotient hG⟩

/-- **Goldie's Second Theorem (Wedderburn–Artin Matrix Form).** For any prime left Goldie ring $R$
equipped with `[OreLocalization.OreSet R⁰]`, `GoldieQuotient R` is isomorphic to a matrix ring
$M_n(D)$ for some $n \ge 1$ (`NeZero n`) and division ring $D$. -/
theorem IsPrimeRing.exists_ringEquiv_matrix_divisionRing_goldieQuotient
    [OreLocalization.OreSet R⁰] (hp : IsPrimeRing R) (hG : IsLeftGoldieRing R) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D),
      Nonempty (GoldieQuotient R ≃+* Matrix (Fin n) (Fin n) D) := by
  have ⟨_, _⟩ := hp.isSimpleRing_and_isArtinianRing_goldieQuotient hG
  exact IsSimpleRing.exists_ringEquiv_matrix_divisionRing (GoldieQuotient R)

end GoldiesTheorems

section NonsingularWeakInjectivity

universe u v w

variable {R : Type u} {M : Type v} {E : Type w} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E]

/-- Over a ring $R$ where ${}_R R$ has finite Goldie dimension, scalar multiplication by any
regular element $s \in R^0$ on a nonsingular Baer $R$-module $E$ is bijective. -/
theorem Module.IsNonsingular.bijective_smul_of_baer (hdim : Module.HasFiniteGoldieDim R R)
    (hns : Module.IsNonsingular R E) (hbaer : Module.Baer R E) (s : R⁰) :
    Function.Bijective (fun x : E ↦ (s : R) • x) := by
  have hs_ann := torsionOf_eq_bot_of_mem_nonZeroDivisors s.property
  have hker : LinearMap.ker (LinearMap.mulRight R (s : R)) = ⊥ := by
    rw [← hs_ann]; ext x; simp [Ideal.mem_torsionOf_iff]
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
  · dsimp only at h
    have h0 : (s : R) • (x₁ - x₂) = 0 := by rw [smul_sub, h, sub_self]
    have hle : Submodule.span R {(s : R)} ≤ Ideal.torsionOf R E (x₁ - x₂) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (by rwa [Ideal.mem_torsionOf_iff])
    exact sub_eq_zero.mp (Module.isNonsingular_iff_forall_ne_zero.mp hns _
      ((isEssential_span_singleton_of_torsionOf_eq_bot hdim hs_ann).mono hle))
  · obtain ⟨g, hg⟩ := hbaer.extension_property (LinearMap.mulRight R (s : R))
      (LinearMap.ker_eq_bot.mp hker) (LinearMap.toSpanSingleton R E y)
    refine ⟨g 1, ?_⟩
    have h1 := LinearMap.congr_fun hg 1
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul,
      LinearMap.toSpanSingleton_apply, one_smul] at h1
    have hg1 : g ((s : R) • (1 : R)) = (s : R) • g 1 := g.map_smul (s : R) 1
    rw [smul_eq_mul, mul_one] at hg1; rwa [hg1] at h1

/-- Monoid homomorphism $R^0 \to (\mathrm{End}_{\mathbb{Z}}(E))^\times$ induced by regular scalar
actions on a nonsingular Baer module $E$. -/
noncomputable def Module.IsNonsingular.baerDenomUnitsHom (hdim : Module.HasFiniteGoldieDim R R)
    (hns : Module.IsNonsingular R E) (hbaer : Module.Baer R E) : R⁰ →* (AddMonoid.End E)ˣ :=
  let e : R⁰ → E ≃+ E := fun s ↦ AddEquiv.ofBijective (Module.toAddMonoidEnd R E (s : R))
    (hns.bijective_smul_of_baer hdim hbaer s)
  { toFun := fun s ↦ ⟨(e s).toAddMonoidHom, (e s).symm.toAddMonoidHom,
      AddMonoidHom.ext (e s).right_inv, AddMonoidHom.ext (e s).left_inv⟩
    map_one' := Units.ext (AddMonoidHom.ext fun x ↦ one_smul R x)
    map_mul' := fun s₁ s₂ ↦ Units.ext (AddMonoidHom.ext fun x ↦ mul_smul (s₁ : R) (s₂ : R) x) }

/-- Definitional unfolding of `Module.IsNonsingular.baerDenomUnitsHom`. -/
lemma Module.IsNonsingular.baerDenomUnitsHom_def (hdim : Module.HasFiniteGoldieDim R R)
    (hns : Module.IsNonsingular R E) (hbaer : Module.Baer R E) (s : R⁰) :
    ((hns.baerDenomUnitsHom hdim hbaer s : (AddMonoid.End E)ˣ) : AddMonoid.End E) =
      Module.toAddMonoidEnd R E (s : R) := rfl

/-- Evaluating `baerDenomUnitsHom` at $s \in R^0$ and $x \in E$ yields $(s : R) \cdot x$. -/
@[simp, grind =]
theorem Module.IsNonsingular.baerDenomUnitsHom_apply_apply (hdim : Module.HasFiniteGoldieDim R R)
    (hns : Module.IsNonsingular R E) (hbaer : Module.Baer R E) (s : R⁰) (x : E) :
    ((hns.baerDenomUnitsHom hdim hbaer s : (AddMonoid.End E)ˣ) : AddMonoid.End E) x =
      (s : R) • x := rfl

/-- Canonical `GoldieQuotient R`-module structure extending `Module R E` on any nonsingular Baer
module $E$ when ${}_R R$ has finite Goldie dimension. -/
@[instance_reducible]
noncomputable def Module.IsNonsingular.moduleGoldieQuotient [OreLocalization.OreSet R⁰]
    (hdim : Module.HasFiniteGoldieDim R R) (hns : Module.IsNonsingular R E)
    (hbaer : Module.Baer R E) : Module (GoldieQuotient R) E :=
  Module.compHom E (OreLocalization.universalHom (Module.toAddMonoidEnd R E)
    (hns.baerDenomUnitsHom hdim hbaer) (fun s ↦ (hns.baerDenomUnitsHom_def hdim hbaer s).symm))

/-- Compatibility of `Module.IsNonsingular.moduleGoldieQuotient` with scalar multiplication by $R$
along `OreLocalization.numeratorRingHom`. -/
theorem Module.IsNonsingular.numeratorRingHom_smul [OreLocalization.OreSet R⁰]
    (hdim : Module.HasFiniteGoldieDim R R) (hns : Module.IsNonsingular R E)
    (hbaer : Module.Baer R E) (r : R) (x : E) :
    @HSMul.hSMul (GoldieQuotient R) E E
      (@instHSMul (GoldieQuotient R) E (hns.moduleGoldieQuotient hdim hbaer).toSMul)
      (OreLocalization.numeratorRingHom r) x = r • x := by
  have hcomm := OreLocalization.universalHom_commutes (Module.toAddMonoidEnd R E)
    (hns.baerDenomUnitsHom hdim hbaer) (fun s ↦ (hns.baerDenomUnitsHom_def hdim hbaer s).symm)
    (r := r)
  exact DFunLike.congr_fun hcomm x

/-- Uniqueness of the `GoldieQuotient R`-module structure extending `Module R E` on a nonsingular
Baer module $E$ along `OreLocalization.numeratorRingHom`. -/
theorem Module.IsNonsingular.moduleGoldieQuotient_unique [OreLocalization.OreSet R⁰]
    (hdim : Module.HasFiniteGoldieDim R R) (hns : Module.IsNonsingular R E)
    (hbaer : Module.Baer R E) (m : Module (GoldieQuotient R) E)
    (hm : ∀ (r : R) (x : E),
      @HSMul.hSMul (GoldieQuotient R) E E (@instHSMul (GoldieQuotient R) E m.toSMul)
        (OreLocalization.numeratorRingHom r) x = r • x) :
    m = hns.moduleGoldieQuotient hdim hbaer := by
  let m₀ : Module (GoldieQuotient R) E := hns.moduleGoldieQuotient hdim hbaer
  refine Module.ext' m m₀ fun q x ↦ ?_
  induction q using OreLocalization.ind with | _ a s =>
  let us : (GoldieQuotient R)ˣ := OreLocalization.numeratorUnit s
  have hus : (us : GoldieQuotient R) = OreLocalization.numeratorRingHom (s : R) := rfl
  let sm₁ : GoldieQuotient R → E → E := fun q y ↦
    @HSMul.hSMul (GoldieQuotient R) E E (@instHSMul (GoldieQuotient R) E m.toSMul) q y
  let sm₀ : GoldieQuotient R → E → E := fun q y ↦
    @HSMul.hSMul (GoldieQuotient R) E E (@instHSMul (GoldieQuotient R) E m₀.toSMul) q y
  have hmul₁ : ∀ q₁ q₂ y, sm₁ (q₁ * q₂) y = sm₁ q₁ (sm₁ q₂ y) := m.toMulAction.mul_smul
  have hmul₀ : ∀ q₁ q₂ y, sm₀ (q₁ * q₂) y = sm₀ q₁ (sm₀ q₂ y) := m₀.toMulAction.mul_smul
  have hone₀ : ∀ y, sm₀ 1 y = y := m₀.toMulAction.one_smul
  have hm₁ : ∀ r y, sm₁ (OreLocalization.numeratorRingHom r) y = r • y := hm
  have hm₀ : ∀ r y, sm₀ (OreLocalization.numeratorRingHom r) y = r • y :=
    hns.numeratorRingHom_smul hdim hbaer
  have h1 : sm₀ us (sm₁ (a /ₒ s) x) = a • x := by
    rw [hus, hm₀, ← hm₁ (s : R), ← hmul₁, GoldieQuotient.numeratorRingHom_mul_oreDiv, hm₁ a]
  have h0 : sm₀ us (sm₀ (a /ₒ s) x) = a • x := by
    rw [hus, ← hmul₀, GoldieQuotient.numeratorRingHom_mul_oreDiv, hm₀]
  have heq := congr_arg (sm₀ ↑us⁻¹) (h1.trans h0.symm)
  rwa [← hmul₀, ← hmul₀, Units.inv_mul, hone₀, hone₀] at heq

/-- Nonvanishing corner element in an Artinian left Ore localization $h : R \to Q$ at $R^0$: for any
nonzero idempotent $e \in Q$ and $s \in R^0$, $e \cdot h(s) \cdot h(r_0) \cdot e \ne 0$ for some
$r_0 \in R$. -/
theorem OreLocalization.IsLeftOreLocalization.exists_idem_mul_ne_zero {Q : Type*} [Ring Q]
    [IsArtinianRing Q] {h : R →+* Q} (hh : OreLocalization.IsLeftOreLocalization R⁰ h)
    {e : Q} (he_idem : e * e = e) (he0 : e ≠ 0) (s : R⁰) :
    ∃ r₀ : R, e * h s * h r₀ * e ≠ 0 := by
  by_contra hall; push Not at hall
  obtain ⟨a₁, v, hv_es⟩ := hh.exists_mul_eq (e * h s)
  have hJe : ∀ x ∈ Ring.rightMulSpan a₁, h x * e = 0 := fun x hx ↦ by
    rw [Ring.rightMulSpan_def] at hx
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      rcases hm with ⟨r, rfl⟩
      calc h (a₁ * r) * e = (h v * (e * h s)) * h r * e := by rw [hv_es, map_mul]
        _ = h v * (e * h s * h r * e) := by simp [mul_assoc]
        _ = 0 := by rw [hall r, mul_zero]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add, add_mul, ih1, ih2, add_zero]
    | smul b _ _ ih => rw [smul_eq_mul, map_mul, mul_assoc, ih, mul_zero]
  let W : Submodule Q Q := Submodule.span Q (h '' (Ring.rightMulSpan a₁ : Set R))
  have hWe0 : ∀ y ∈ W, y * e = 0 := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hm => rcases hm with ⟨x, hxJ, rfl⟩; exact hJe x hxJ
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [add_mul, ih1, ih2, add_zero]
    | smul b _ _ ih => rw [smul_eq_mul, mul_assoc, ih, mul_zero]
  obtain ⟨u_v, huv⟩ := hh.isUnit v; obtain ⟨u_s, hus⟩ := hh.isUnit s
  have ha₁J : a₁ ∈ Ring.rightMulSpan a₁ := by
    rw [Ring.rightMulSpan_def]; exact Submodule.subset_span ⟨1, mul_one a₁⟩
  have ha₁W : h a₁ ∈ W := Submodule.subset_span ⟨a₁, ha₁J, rfl⟩
  have hesW : e * h s ∈ W := by
    have heq : e * h s = (↑u_v⁻¹ : Q) • h a₁ := u_v.isUnit.mul_left_cancel (by
      calc (u_v : Q) * (e * h s) = h a₁ := by rw [huv, hv_es]
        _ = (u_v : Q) * ((↑u_v⁻¹ : Q) • h a₁) := by
            rw [smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul])
    exact heq ▸ W.smul_mem _ ha₁W
  have heW : e ∈ W := by
    have hmul := hh.mul_mem_span_image_of_isArtinianRing
      (fun _ hx r ↦ Ring.mul_mem_rightMulSpan hx r) (e * h s) hesW ↑u_s⁻¹
    rwa [mul_assoc, ← hus, Units.mul_inv, mul_one] at hmul
  exact he0 (by rw [← he_idem]; exact hWe0 e heW)

private lemma exists_linearEquiv_simple_mem_of_oreLocalization {Q : Type*} [Ring Q]
    [IsSemisimpleRing Q] [Module Q E] {h : R →+* Q}
    (hlore : OreLocalization.IsLeftOreLocalization R⁰ h)
    (hrore : OreLocalization.IsRightOreLocalization R⁰ h)
    (hsmul : ∀ (r : R) (x : E), h r • x = r • x)
    {M' : Submodule R E} (hM' : TauCeti.IsEssential M') (P : Submodule Q E) [IsSimpleModule Q P]
    {k : ℕ} (z : Fin k → P) : ∃ φ : P ≃ₗ[Q] P, ∀ j : Fin k, ((φ (z j) : P) : E) ∈ M' := by
  let PR : Submodule R E :=
    { carrier := P, add_mem' := P.add_mem, zero_mem' := P.zero_mem
      smul_mem' := fun r {x} hx ↦ by change r • x ∈ P; rw [← hsmul]; exact P.smul_mem _ hx }
  have hPR_ne : PR ≠ ⊥ := by
    have _ : Nontrivial P := IsSimpleModule.nontrivial Q P
    obtain ⟨p, hp⟩ := exists_ne (0 : P); intro h0
    exact hp (Subtype.ext ((Submodule.mem_bot R).mp (h0 ▸ p.property)))
  obtain ⟨m₀, ⟨hm₀M, hm₀P⟩, hm₀0⟩ :=
    (Submodule.ne_bot_iff _).mp (fun h0 ↦ hPR_ne ((TauCeti.isEssential_iff.mp hM') PR h0))
  let m : P := ⟨m₀, hm₀P⟩
  have hm0 : m ≠ 0 := fun h0 ↦ hm₀0 (congr_arg Subtype.val h0)
  let π : Q →ₗ[Q] P := LinearMap.toSpanSingleton Q P m
  have hπ_surj : Function.Surjective π := IsSimpleModule.toSpanSingleton_surjective Q hm0
  obtain ⟨c, hc_idem, hker⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (LinearMap.ker π)
  let e : Q := 1 - c
  have hce : c * e = 0 := by dsimp [e]; rw [mul_sub, mul_one, hc_idem.eq, sub_self]
  have hee : e * e = e := by dsimp [e]; rw [sub_mul, one_mul, hce, sub_zero]
  have hcm : c • m = 0 := LinearMap.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self c)
  have hem : e • m = m := by dsimp [e]; rw [sub_smul, one_smul, hcm, sub_zero]
  have hqe0 : ∀ q : Q, q • m = 0 ↔ q * e = 0 := fun q ↦ ⟨fun hq ↦ by
    rcases Submodule.mem_span_singleton.mp (hker ▸ LinearMap.mem_ker.mpr hq) with ⟨u, rfl⟩
    rw [smul_eq_mul, mul_assoc, hce, mul_zero], fun hq ↦ by
    have hqc : q = q * c := by
      calc q = q * 1 - q * e := by rw [hq, mul_one, sub_zero]
        _ = q * c := by dsimp [e]; rw [mul_sub, mul_one, sub_sub_cancel]
    rw [hqc, mul_smul, hcm, smul_zero]⟩
  have he0 : e ≠ 0 := fun h0 ↦ hm0 (by rw [← hem, h0, zero_smul])
  choose q₀ hq₀ using fun j : Fin k ↦ hπ_surj (z j)
  let w : Fin k → Q := fun j ↦ q₀ j * e
  have hwm : ∀ j, w j • m = z j := fun j ↦ by dsimp [w]; rw [mul_smul, hem]; exact hq₀ j
  obtain ⟨s, a, hws⟩ := hrore.exists_common_right_denom w
  obtain ⟨r₀, hr₀⟩ := hlore.exists_idem_mul_ne_zero hee he0 s
  let d : Q := e * h s * h r₀ * e
  let μ : Q →ₗ[Q] P := π.comp (LinearMap.mulRight Q d)
  have hker_le : LinearMap.ker π ≤ LinearMap.ker μ := fun q hq ↦ by
    rw [LinearMap.mem_ker] at hq ⊢; change (q * d) • m = 0
    have hqd : q * d = 0 := by
      dsimp [d]; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, (hqe0 q).mp hq,
        zero_mul, zero_mul, zero_mul]
    rw [hqd, zero_smul]
  let eQ := LinearMap.quotKerEquivOfSurjective π hπ_surj
  let ψ : P →ₗ[Q] P := ((LinearMap.ker π).liftQ μ hker_le).comp eQ.symm.toLinearMap
  have hψ_apply : ∀ q : Q, ψ (q • m) = (q * d) • m := fun q ↦ by
    have heQ : eQ.symm (π q) = Submodule.Quotient.mk q :=
      eQ.injective (by rw [eQ.apply_symm_apply]; rfl)
    change (LinearMap.ker π).liftQ μ hker_le (eQ.symm (π q)) = (q * d) • m
    rw [heQ]; rfl
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ hr₀ <| by
    have hde : d * e = d := by dsimp [d]; rw [mul_assoc, hee]
    have hd0 : d • m = 0 := by
      have h1 := LinearMap.congr_fun h0 m
      have hm1 : m = (1 : Q) • m := (one_smul _ _).symm
      rw [hm1, hψ_apply, one_mul] at h1; exact h1
    change d = 0; rw [← hde]; exact (hqe0 d).mp hd0
  refine ⟨LinearEquiv.ofBijective ψ (LinearMap.bijective_of_ne_zero hψ_ne), fun j ↦ ?_⟩
  change (ψ (z j) : E) ∈ M'
  rw [← hwm j, hψ_apply]
  have hwjd : w j * d = h (a j * r₀) * e := by
    have hwje : w j * e = w j := by dsimp [w]; rw [mul_assoc, hee]
    dsimp [d]; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hwje, hws j, ← map_mul]
  rw [hwjd, mul_smul, hem]; change h (a j * r₀) • m₀ ∈ M'
  rw [hsmul]; exact M'.smul_mem _ hm₀M

private lemma exists_aut_map_le_of_oreLocalization {Q : Type*} [Ring Q] [IsSemisimpleRing Q]
    [Module Q E] {h : R →+* Q} (hlore : OreLocalization.IsLeftOreLocalization R⁰ h)
    (hrore : OreLocalization.IsRightOreLocalization R⁰ h)
    (hsmul : ∀ (r : R) (x : E), h r • x = r • x) {M' F : Submodule R E}
    (hM' : TauCeti.IsEssential M') (hF : F.FG) :
    ∃ α : E ≃ₗ[R] E, F.map α.toLinearMap ≤ M' := by
  classical
  obtain ⟨s, hsF⟩ := hF
  let V : Submodule Q E := Submodule.span Q (s : Set E)
  have _ : Module.Finite Q V := Module.Finite.span_of_finite Q s.finite_toSet
  obtain ⟨n, S, eV, hS_simple⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp Q V
  let ιS : ∀ i : Fin n, S i →ₗ[Q] E := fun i ↦
    V.subtype.comp (eV.symm.toLinearMap.comp (DFinsupp.lsingle (R := Q) (M := fun j ↦ S j) i))
  have hιS_inj : ∀ i, Function.Injective (ιS i) := fun i ↦
    V.injective_subtype.comp
      (eV.symm.injective.comp fun _ _ h ↦ by simpa using DFunLike.congr_fun h i)
  let P : Fin n → Submodule Q E := fun i ↦ LinearMap.range (ιS i)
  let eP : ∀ i, S i ≃ₗ[Q] P i := fun i ↦ LinearEquiv.ofInjective (ιS i) (hιS_inj i)
  have _ : ∀ i, IsSimpleModule Q (P i) := fun i ↦
    have := hS_simple i
    IsSimpleModule.congr (eP i).symm
  let eqFin := s.equivFin.symm
  let g : Fin s.card → V := fun j ↦ ⟨(eqFin j).val, Submodule.subset_span (eqFin j).property⟩
  choose φ hφ using fun i : Fin n ↦
    exists_linearEquiv_simple_mem_of_oreLocalization hlore hrore hsmul hM' (P i)
      (fun j : Fin s.card ↦ eP i (eV (g j) i))
  let ψ : ∀ i : Fin n, S i ≃ₗ[Q] S i := fun i ↦ (eP i).trans ((φ i).trans (eP i).symm)
  let φV : V ≃ₗ[Q] V := eV.trans ((DFinsupp.mapRange.linearEquiv ψ).trans eV.symm)
  have hφV_mem : ∀ j : Fin s.card, (φV (g j) : E) ∈ M' := fun j ↦ by
    have hsum_d : DFinsupp.mapRange.linearEquiv ψ (eV (g j)) =
        ∑ i : Fin n, DFinsupp.lsingle (R := Q) (M := fun k ↦ S k) i (ψ i (eV (g j) i)) := by
      ext i; simp
    have hval : (φV (g j) : E) = ∑ i : Fin n, ((φ i (eP i (eV (g j) i)) : P i) : E) := by
      change V.subtype (eV.symm (DFinsupp.mapRange.linearEquiv ψ (eV (g j)))) = _
      rw [hsum_d, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ congr_arg Subtype.val ((eP i).apply_symm_apply _)
    rw [hval]; exact Submodule.sum_mem M' fun i _ ↦ hφ i j
  obtain ⟨W, hVW⟩ := exists_isCompl V
  let p := V.projectionOnto W hVW
  have hpv : ∀ v : V, p (v : E) = v := Submodule.projectionOnto_apply_left hVW
  let fQ : E →ₗ[Q] E := V.subtype.comp (φV.toLinearMap.comp p) + (LinearMap.id - V.subtype.comp p)
  let gQ : E →ₗ[Q] E :=
    V.subtype.comp (φV.symm.toLinearMap.comp p) + (LinearMap.id - V.subtype.comp p)
  have hp_sub : ∀ x : E, p (x - (p x : E)) = 0 := fun x ↦ by rw [map_sub, hpv (p x), sub_self]
  let α : E ≃ₗ[R] E :=
    { toFun := fQ, invFun := gQ, map_add' := fQ.map_add
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, ← hsmul r]; exact fQ.map_smul _ x
      left_inv := fun x ↦ by
        simp only [fQ, gQ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, map_add, hpv,
              hp_sub,
          map_zero, LinearEquiv.symm_apply_apply]
        abel
      right_inv := fun x ↦ by
        simp only [fQ, gQ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, map_add, hpv,
              hp_sub,
          map_zero, LinearEquiv.apply_symm_apply]
        abel }
  refine ⟨α, ?_⟩; rw [← hsF, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, hxs, rfl⟩
  let j : Fin s.card := s.equivFin ⟨x, hxs⟩
  have hxj : (g j : E) = x := by simp only [g, eqFin, j, Equiv.symm_apply_apply]
  have hαg : α.toLinearMap (g j : E) = (φV (g j) : E) := by
    change fQ (g j : E) = (φV (g j) : E); simp [fQ, hpv]
  rw [← hxj, hαg]; exact hφV_mem j

/-- Over a two-sided semiprime Goldie ring $R$, for any essential monomorphism
$\varepsilon : M \to_R E$ of a nonsingular left $R$-module $M$ into a Baer $R$-module $E$ and any
finitely generated submodule $F \le E$, there exists $\alpha : E \simeq_R E$ with
$F.\mathrm{map}\; \alpha \le \mathrm{range}(\varepsilon)$. -/
theorem Module.IsNonsingular.exists_aut_map_le_range_of_baer
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular R M)
    {ε : M →ₗ[R] E} (hε_inj : Function.Injective ε)
    (hε_ess : TauCeti.IsEssential (LinearMap.range ε)) (hbaer : Module.Baer R E)
    {F : Submodule R E} (hF : F.FG) :
    ∃ α : E ≃ₗ[R] E, F.map α.toLinearMap ≤ LinearMap.range ε := by
  let _ : OreLocalization.OreSet R⁰ := hsp.oreSetLeftGoldie hG.isLeftGoldieRing
  have _ : IsSemisimpleRing (GoldieQuotient R) :=
    hsp.isSemisimpleRing_goldieQuotient hG.isLeftGoldieRing
  have hnsE : Module.IsNonsingular R E := (hε_ess.isNonsingular_iff_of_injective hε_inj).mp hM
  have hdim := hG.isLeftGoldieRing.hasFiniteGoldieDim
  let _ : Module (GoldieQuotient R) E := hnsE.moduleGoldieQuotient hdim hbaer
  exact exists_aut_map_le_of_oreLocalization
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom
    (hsp.isRightOreLocalization_goldieQuotient hG.isRightGoldieRing)
    (hnsE.numeratorRingHom_smul hdim hbaer) hε_ess hF

/-- **López-Permouth–Rizvi–Yousif Injective Envelope Automorphism Theorem.** Over a two-sided
semiprime Goldie ring $R$, for any injective envelope $\varepsilon : M \to_R E$
(`TauCeti.IsInjectiveEnvelope ε`, with `[Small.{w} R]`) of a nonsingular left $R$-module $M$ and
any finitely generated submodule $F \le E$, there exists $\alpha : E \simeq_R E$ mapping $F$ into
$\mathrm{range}(\varepsilon)$. -/
theorem Module.IsNonsingular.exists_aut_map_le_range_of_isInjectiveEnvelope [Small.{w} R]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular R M)
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) {F : Submodule R E} (hF : F.FG) :
    ∃ α : E ≃ₗ[R] E, F.map α.toLinearMap ≤ LinearMap.range ε :=
  hM.exists_aut_map_le_range_of_baer hsp hG hε.injective hε.isEssential_range
    (Module.Baer.of_injective hε.moduleInjective) hF

/-- **Weak Injectivity of Nonsingular Left Modules (`TauCeti.IsInjectiveEnvelope`).** Over a
two-sided semiprime Goldie ring $R$, for any injective envelope $\varepsilon : M \to_R E$
(`TauCeti.IsInjectiveEnvelope ε`, with `[Small.{w} R]`) of a nonsingular left $R$-module $M$ and
any finitely generated submodule $F \le E$, there exists $X \le E$ with $F \le X$ and
$X \simeq_R M$. -/
theorem Module.IsNonsingular.exists_submodule_le_and_equiv_of_isInjectiveEnvelope [Small.{w} R]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular R M)
    {ε : M →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) {F : Submodule R E} (hF : F.FG) :
    ∃ X : Submodule R E, F ≤ X ∧ Nonempty (X ≃ₗ[R] M) := by
  obtain ⟨α, hα⟩ := hM.exists_aut_map_le_range_of_isInjectiveEnvelope hsp hG hε hF
  let M' := LinearMap.range ε
  have eM' : M ≃ₗ[R] M' := LinearEquiv.ofInjective ε hε.injective
  exact ⟨M'.map α.symm.toLinearMap, fun x hx ↦ ⟨α x, hα ⟨x, hx, rfl⟩, α.symm_apply_apply x⟩,
    ⟨(α.symm.submoduleMap M').symm.trans eM'.symm⟩⟩

/-- **Existence of Weakly Injective Envelope (`TauCeti.exists_isInjectiveEnvelope`).** Over a
two-sided semiprime Goldie ring $R$ (`[Small.{v} R]`), every nonsingular left $R$-module $M$ admits
an injective envelope $\varepsilon : M \to_R E$ in its own universe inside which every finitely
generated submodule $F \le E$ is both moved into $\mathrm{range}(\varepsilon)$ by an automorphism of
$E$ and contained in a submodule $X \le E$ isomorphic to $M$. -/
theorem Module.IsNonsingular.exists_isInjectiveEnvelope_and_weaklyInjective [Small.{v} R]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular R M) :
    ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q) (ε : M →ₗ[R] Q),
      TauCeti.IsInjectiveEnvelope ε ∧
        (∀ F : Submodule R Q, F.FG →
          (∃ α : Q ≃ₗ[R] Q, F.map α.toLinearMap ≤ LinearMap.range ε) ∧
            ∃ X : Submodule R Q, F ≤ X ∧ Nonempty (X ≃ₗ[R] M)) := by
  obtain ⟨Q, hAdd, hMod, ε, hε⟩ := TauCeti.exists_isInjectiveEnvelope R M
  exact ⟨Q, hAdd, hMod, ε, hε, fun F hF ↦
    ⟨hM.exists_aut_map_le_range_of_isInjectiveEnvelope hsp hG hε hF,
     hM.exists_submodule_le_and_equiv_of_isInjectiveEnvelope hsp hG hε hF⟩⟩

/-- **López-Permouth–Rizvi–Yousif Injective Envelope Automorphism Theorem for Right Modules.** Over
a two-sided semiprime Goldie ring $R$, for any injective envelope $\varepsilon : M' \to E'$ of a
nonsingular right $R$-module $M'$ (`[Small.{w} R]`) and any finitely generated right $R$-submodule
$F \le E'$, there exists $\alpha : E' \simeq_{R^{\mathrm{op}}} E'$ mapping $F$ into
$\mathrm{range}(\varepsilon)$. -/
theorem Module.IsNonsingular.exists_aut_op_map_le_range_of_isInjectiveEnvelope
    {M' : Type v} {E' : Type w} [AddCommGroup M'] [Module Rᵐᵒᵖ M']
    [AddCommGroup E'] [Module Rᵐᵒᵖ E'] [Small.{w} R]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular Rᵐᵒᵖ M')
    {ε : M' →ₗ[Rᵐᵒᵖ] E'} (hε : TauCeti.IsInjectiveEnvelope ε) {F : Submodule Rᵐᵒᵖ E'} (hF : F.FG) :
    ∃ α : E' ≃ₗ[Rᵐᵒᵖ] E', F.map α.toLinearMap ≤ LinearMap.range ε := by
  have : Small.{w} Rᵐᵒᵖ := small_of_injective MulOpposite.unop_injective
  exact Module.IsNonsingular.exists_aut_map_le_range_of_isInjectiveEnvelope (R := Rᵐᵒᵖ)
    (isSemiprimeRing_mulOpposite_iff.mpr hsp) (isGoldieRing_mulOpposite_iff.mpr hG) hM hε hF

/-- **Weak Injectivity of Nonsingular Right Modules (`TauCeti.IsInjectiveEnvelope`).** Over a
two-sided semiprime Goldie ring $R$, for any injective envelope $\varepsilon : M' \to E'$ of a
nonsingular right $R$-module $M'$ (`[Small.{w} R]`) and any finitely generated right $R$-submodule
$F \le E'$, there exists $X \le E'$ with $F \le X$ and $X \simeq_{R^{\mathrm{op}}} M'$. -/
theorem Module.IsNonsingular.exists_submodule_op_le_and_equiv_of_isInjectiveEnvelope
    {M' : Type v} {E' : Type w} [AddCommGroup M'] [Module Rᵐᵒᵖ M']
    [AddCommGroup E'] [Module Rᵐᵒᵖ E'] [Small.{w} R]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular Rᵐᵒᵖ M')
    {ε : M' →ₗ[Rᵐᵒᵖ] E'} (hε : TauCeti.IsInjectiveEnvelope ε) {F : Submodule Rᵐᵒᵖ E'} (hF : F.FG) :
    ∃ X : Submodule Rᵐᵒᵖ E', F ≤ X ∧ Nonempty (X ≃ₗ[Rᵐᵒᵖ] M') := by
  have : Small.{w} Rᵐᵒᵖ := small_of_injective MulOpposite.unop_injective
  exact Module.IsNonsingular.exists_submodule_le_and_equiv_of_isInjectiveEnvelope (R := Rᵐᵒᵖ)
    (isSemiprimeRing_mulOpposite_iff.mpr hsp) (isGoldieRing_mulOpposite_iff.mpr hG) hM hε hF

/-- **Existence of Weakly Injective Right-Module Envelope (`TauCeti.exists_isInjectiveEnvelope`).**
Over a two-sided semiprime Goldie ring $R$ (`[Small.{v} R]`), every nonsingular right $R$-module
$M'$ admits an injective envelope $\varepsilon : M' \to E'$ in its own universe inside which every
finitely generated right $R$-submodule $F \le E'$ is contained in a submodule $X \le E'$ isomorphic
to $M'$. -/
theorem Module.IsNonsingular.exists_isInjectiveEnvelope_op_and_weaklyInjective
    {M' : Type v} [AddCommGroup M'] [Module Rᵐᵒᵖ M'] [Small.{v} R]
    (hsp : IsSemiprimeRing R) (hG : IsGoldieRing R) (hM : Module.IsNonsingular Rᵐᵒᵖ M') :
    ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module Rᵐᵒᵖ Q) (ε : M' →ₗ[Rᵐᵒᵖ] Q),
      TauCeti.IsInjectiveEnvelope ε ∧
        (∀ F : Submodule Rᵐᵒᵖ Q, F.FG →
          (∃ α : Q ≃ₗ[Rᵐᵒᵖ] Q, F.map α.toLinearMap ≤ LinearMap.range ε) ∧
            ∃ X : Submodule Rᵐᵒᵖ Q, F ≤ X ∧ Nonempty (X ≃ₗ[Rᵐᵒᵖ] M')) := by
  have : Small.{v} Rᵐᵒᵖ := small_of_injective MulOpposite.unop_injective
  exact Module.IsNonsingular.exists_isInjectiveEnvelope_and_weaklyInjective (R := Rᵐᵒᵖ)
    (isSemiprimeRing_mulOpposite_iff.mpr hsp) (isGoldieRing_mulOpposite_iff.mpr hG) hM

end NonsingularWeakInjectivity
