module

public import PaperLib.LinearAlgebra.Grassmannian.Decomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertDecomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertSectionFibers
public import PaperLib.LinearAlgebra.Grassmannian.SchubertVariety

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Grassmannian.FiniteCard
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Non-Vanishing Lower Bound for Exterior Forms on Schubert Varieties

This module proves the Xiang / Ghorpade–Singh lower bound on the non-vanishing locus of an
exterior `(m - ℓ)`-form on a Schubert variety `Ω_α(b) ⊆ Gr_K(ℓ, V)` over a finite field `K`
(Xiang 2008, Theorem 2; Ghorpade–Singh 2018, Theorem 3.6), together with the partition and
flag-chain helpers used in the inductive analysis of Schubert hyperplane sections, all under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Grassmannian.card_not_wedgeAnnihilates_schubertSubvariety_ge`: if `z : ⋀^(m - ℓ) V` does not
  wedge-annihilate all of `Ω_α(b)`, then at least `|K|^(schubertDim α)` planes in `Ω_α(b)` are not
  wedge-annihilated by `z`.

## References

* Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen, *Towards the characterization of minimum weight
  codewords of Schubert codes*, arXiv:2603.14247 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset LinearAlgebra.Projectivization

namespace Grassmannian

/-! ### 1. Counting, Partition, and Flag-Chain Helpers -/

section Helpers

variable {K : Type*} [Field K]

lemma natCard_subtype_split {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x : α // P x} =
      Nat.card {x : α // P x ∧ ¬ Q x} + Nat.card {x : α // P x ∧ Q x} := by
  classical
  cases nonempty_fintype α
  have e : {x : α // P x} ≃ {x : α // P x ∧ ¬ Q x} ⊕ {x : α // P x ∧ Q x} :=
    ⟨fun x ↦ if h : Q x.val then Sum.inr ⟨x.val, x.property, h⟩ else Sum.inl ⟨x.val, x.property, h⟩,
     Sum.elim (fun x ↦ ⟨x.val, x.property.1⟩) (fun x ↦ ⟨x.val, x.property.1⟩),
     fun x ↦ by dsimp only; split_ifs <;> rfl,
     fun s ↦ by cases s with | inl x => simp [x.property.2] | inr x => simp [x.property.2]⟩
  rw [Nat.card_congr e, Nat.card_sum]

lemma sum_ite_const_eq_mul_card {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (c : ℕ) :
    (∑ a : α, if P a then c else 0) = Nat.card {a : α // P a} * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma natCard_pos_of_exists {α : Type*} [Finite α] {P : α → Prop} (h : ∃ x, P x) :
    0 < Nat.card {x : α // P x} := by
  rcases h with ⟨x, hx⟩; have : Nonempty {x : α // P x} := ⟨⟨x, hx⟩⟩; exact Nat.card_pos

lemma mul_sub_one_qBinom_add_one {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    (q - 1) * qBinom q r 1 + 1 = q ^ r := by
  rw [qBinom_one_right]; induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hmul : (q - 1) * q ^ r = q ^ r * q - q ^ r := by rw [Nat.sub_mul, one_mul, mul_comm]
    have hle : q ^ r ≤ q ^ r * q := Nat.le_mul_of_pos_right _ (by omega)
    omega

lemma orderEmbedding_fin_apply_eq {ℓ : ℕ} (α : Fin ℓ ↪o Fin ℓ) (i : Fin ℓ) :
    (α i : ℕ) = i.val := by
  have h1 : i.val ≤ (α i : ℕ) := val_le_orderEmbedding_apply α i
  have hmono : ∀ t : ℕ, (ht : i.val + t < ℓ) → (α i : ℕ) + t ≤ (α ⟨i.val + t, ht⟩ : ℕ) := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht
      have hstep : (α ⟨i.val + t, by omega⟩ : ℕ) < (α ⟨i.val + (t + 1), ht⟩ : ℕ) :=
        α.strictMono (Fin.lt_def.mpr (by dsimp; omega))
      have := iht (by omega); omega
  have hlast := hmono (ℓ - 1 - i.val) (by omega)
  have hlt : (α ⟨i.val + (ℓ - 1 - i.val), by omega⟩ : ℕ) < ℓ := (α _).isLt
  omega

lemma finrank_sup_span_singleton {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) {v : V} (hv : v ∉ U) :
    Module.finrank K ↥(U ⊔ K ∙ v) = Module.finrank K U + 1 := by
  have hinf : U ⊓ K ∙ v = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, hxv⟩ ↦ by
    rcases Submodule.mem_span_singleton.mp hxv with ⟨t, rfl⟩
    by_cases ht : t = 0
    · simp [ht]
    · exfalso; exact hv (by simpa [ht] using U.smul_mem t⁻¹ hxU)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ v)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton (fun h : v = 0 ↦ hv (h ▸ U.zero_mem))]
    at hadd
  exact hadd

lemma finrank_comap_inf_eq {V : Type*} [AddCommGroup V] [Module K V]
    {U W F : Submodule K V} {F' : Submodule K U}
    (hF : F'.map U.subtype = F) :
    Module.finrank K ↥(W.comap U.subtype ⊓ F') = Module.finrank K ↥(W ⊓ F) := by
  have hFU : F ≤ U := by rw [← hF]; rintro _ ⟨y, _, rfl⟩; exact y.property
  have hmap : (W.comap U.subtype ⊓ F').map U.subtype = W ⊓ F := by
    rw [Submodule.map_inf U.subtype U.injective_subtype, Submodule.map_comap_eq,
      Submodule.range_subtype, hF, inf_comm U W, inf_assoc, inf_eq_right.mpr hFU]
  rw [LinearEquiv.finrank_eq
    ((W.comap U.subtype ⊓ F').equivMapOfInjective U.subtype U.injective_subtype), hmap]

lemma finrank_comap_initFlag_inf_eq {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ' m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin (ℓ' + 1) ↪o Fin m) (hm : 1 ≤ m)
    {k : Fin (ℓ' + 1)} (hk_mem : k ∈ schubertBlockEnds α) (W : Submodule K V)
    {i : Fin (ℓ' + 1)} (hik : i ≤ k) {j : Fin (m - 1)} (hj : (j : ℕ) = (α i : ℕ)) :
    Module.finrank K
        ↥(W.comap (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype ⊓
          (initFlagBasis b hm).flag j.succ) =
      Module.finrank K ↥(W ⊓ b.flag (α i).succ) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hα_lt : (α i : ℕ) + 1 < m := by
    have hk_gap := mem_schubertBlockEnds_iff.mp hk_mem
    have h1 : (α i : ℕ) ≤ (α k : ℕ) := α.monotone hik
    have h2 : (α ⟨k.val + 1, hk_gap.1⟩ : ℕ) < m := (α _).isLt; omega
  have hflag : ((initFlagBasis b hm).flag j.succ).map
      (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype = b.flag (α i).succ := by
    have h := flag_initFlagBasis_map b hm ⟨(α i : ℕ) + 1, hα_lt⟩
    convert h using 3
    · apply Fin.ext; simp [hj]
    · apply Fin.ext; rfl
  exact finrank_comap_inf_eq hflag

lemma not_wedgeAnnihilates_map_iff_comap {V : Type*} [AddCommGroup V] [Module K V]
    {p p' ℓ : ℕ} {U : Submodule K V} {z : ⋀[K]^p V} {zU : ⋀[K]^p' U}
    (hz : exteriorPower.IsDecomposable z) (hzU : exteriorPower.IsDecomposable zU)
    (hAnn : exteriorPower.annihilatorSubspace zU =
      (exteriorPower.annihilatorSubspace z).comap U.subtype)
    (L' : Grassmannian K ℓ U) :
    ¬ WedgeAnnihilates z (L'.map U.subtype U.injective_subtype) ↔ ¬ WedgeAnnihilates zU L' := by
  rw [not_wedgeAnnihilates_iff_inf_eq_bot hz, not_wedgeAnnihilates_iff_inf_eq_bot hzU, hAnn]
  have hLU : L'.submodule.map U.subtype ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hinf : (L'.map U.subtype U.injective_subtype).submodule ⊓
      exteriorPower.annihilatorSubspace z =
      (L'.submodule ⊓ (exteriorPower.annihilatorSubspace z).comap U.subtype).map U.subtype := by
    rw [Submodule.map_inf U.subtype U.injective_subtype, map_submodule, Submodule.map_comap_eq,
      Submodule.range_subtype, ← inf_assoc, inf_eq_left.mpr hLU]
  rw [hinf]
  exact ⟨fun h ↦ eq_bot_iff.mpr fun v hv ↦ Subtype.ext
    ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_map_of_mem hv)),
    fun h ↦ by rw [h, Submodule.map_bot]⟩

lemma exists_hyperplane_functional {H : Type*} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {M : Submodule K H}
    (hM : Module.finrank K M + 1 = Module.finrank K H) :
    ∃ f : H →ₗ[K] K, f ≠ 0 ∧ LinearMap.ker f = M := by
  have hfinQ : Module.finrank K (H ⧸ M) = 1 := by
    have := Submodule.finrank_quotient_add_finrank M; omega
  let eM : (H ⧸ M) ≃ₗ[K] K :=
    (Module.finBasisOfFinrankEq K (H ⧸ M) hfinQ).equivFun.trans
      (LinearEquiv.funUnique (Fin 1) K K)
  let f : H →ₗ[K] K := eM.toLinearMap.comp M.mkQ
  have hker : LinearMap.ker f = M := by ext x; simp [f]
  refine ⟨f, fun h0 ↦ ?_, hker⟩
  have : M = ⊤ := by rw [← hker, h0]; simp
  rw [this, finrank_top] at hM; omega

lemma finrank_comap_initFlag_of_not_le {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    {L : Grassmannian K ℓ V}
    (hnot : ¬ L.submodule ≤ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) :
    Module.finrank K ↥(L.submodule.comap (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype) =
      ℓ - 1 := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hfinH : Module.finrank K H = m - 1 := b.finrank_flag _
  have hsup_gt : m - 1 < Module.finrank K ↥(L.submodule ⊔ H) := hfinH ▸
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne le_sup_right fun heq ↦ hnot (le_sup_left.trans heq.symm.le))
  have hsup_le : Module.finrank K ↥(L.submodule ⊔ H) ≤ m := hfinV ▸ Submodule.finrank_le _
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq L.submodule H
  rw [show Module.finrank K ↥(L.submodule ⊔ H) = m by omega, L.finrank_submodule, hfinH] at hadd
  have hfin := LinearEquiv.finrank_eq
    ((L.submodule.comap H.subtype).equivMapOfInjective H.subtype H.injective_subtype)
  rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm] at hfin
  change Module.finrank K ↥(L.submodule.comap H.subtype) = ℓ - 1; omega

lemma card_truncated_equiv {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 0 < ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (P : Grassmannian K ℓ V → Prop)
    (P' : Grassmannian K ℓ ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ) → Prop)
    (hP : ∀ L', P (L'.map (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype
      (Submodule.injective_subtype _)) ↔ P' L') :
    Nonempty ({L' : Grassmannian K ℓ ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ) //
        L' ∈ schubertSubvariety (truncatedFlagBasis b hℓ α) (truncatedSchubertIndex hℓ α) ∧ P' L'} ≃
      {L : Grassmannian K ℓ V // L ∈ schubertSubvariety b α ∧ P L}) := by
  let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
  let eU := subtypeLeEquiv U ℓ
  have hmap : ∀ (L : Grassmannian K ℓ V) (hLU : L.submodule ≤ U),
      (eU ⟨L, hLU⟩).map U.subtype U.injective_subtype = L := fun L hLU ↦ by
    rw [← coe_subtypeLeEquiv_symm_apply U ℓ]; exact Subtype.ext_iff.mp (eU.symm_apply_apply ⟨L,
      hLU⟩)
  exact ⟨⟨fun L' ↦ ⟨L'.val.map U.subtype U.injective_subtype,
      (map_schubertSubvariety_truncated b hℓ α L'.val).mpr L'.property.1,
      (hP L'.val).mpr L'.property.2⟩,
    fun L ↦
      have hLU := submodule_le_flag_of_mem_schubertSubvariety hℓ L.property.1
      ⟨eU ⟨L.val, hLU⟩,
        (map_schubertSubvariety_truncated b hℓ α _).mp ((hmap L.val hLU).symm ▸ L.property.1),
        (hP _).mp ((hmap L.val hLU).symm ▸ L.property.2)⟩,
    fun L' ↦ Subtype.ext (by
      dsimp only
      have hcoe : (⟨L'.val.map U.subtype U.injective_subtype,
          submodule_le_flag_of_mem_schubertSubvariety hℓ
            ((map_schubertSubvariety_truncated b hℓ α L'.val).mpr L'.property.1)⟩ :
          {L : Grassmannian K ℓ V // L.submodule ≤ U}) = eU.symm L'.val :=
        Subtype.ext (coe_subtypeLeEquiv_symm_apply U ℓ L'.val).symm
      rw [hcoe]; exact eU.apply_symm_apply L'.val),
    fun L ↦ Subtype.ext (hmap L.val _)⟩⟩

lemma card_split_initFlag [Finite K] {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ' m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin (ℓ' + 1) ↪o Fin m)
    (hlast : (α ⟨ℓ', by omega⟩ : ℕ) = m - 1)
    {k : Fin (ℓ' + 1)} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) (hm : 1 ≤ m)
    [Fintype {L' : Grassmannian K ℓ' ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) //
      L' ∈ schubertSubvariety (initFlagBasis b hm) (initIndex (Nat.succ_pos ℓ') α hlast)}]
    (P : Grassmannian K (ℓ' + 1) V → Prop) :
    Nat.card {L : Grassmannian K (ℓ' + 1) V // L ∈ schubertSubvariety b α ∧ P L} =
      (∑ L' : {L' : Grassmannian K ℓ' ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) //
          L' ∈ schubertSubvariety (initFlagBasis b hm) (initIndex (Nat.succ_pos ℓ') α hlast)},
        Nat.card {q : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) ⧸ L'.val.submodule //
          P (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val q).val}) +
      Nat.card {L'' : Grassmannian K (ℓ' + 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) //
        L'' ∈ schubertSubvariety (initFlagBasis b hm)
          (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max) ∧
        P (L''.map (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype
          (Submodule.injective_subtype _))} := by
  classical
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let b' := initFlagBasis b hm
  let α' := dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max
  let αInit := initIndex (Nat.succ_pos ℓ') α hlast
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have : Finite V := Module.finite_of_finite K; have : Finite H := Module.finite_of_finite K
  rw [natCard_subtype_split (fun L ↦ L ∈ schubertSubvariety b α ∧ P L) (fun L ↦ L.submodule ≤ H)]
  congr 1
  · let mkL' : ∀ L : Grassmannian K (ℓ' + 1) V, ¬ L.submodule ≤ H → Grassmannian K ℓ' H :=
      fun L hnot ↦ ⟨L.submodule.comap H.subtype, inferInstance,
        finrank_comap_initFlag_of_not_le (Nat.succ_pos ℓ') b hm hnot⟩
    have e : {L : Grassmannian K (ℓ' + 1) V //
          (L ∈ schubertSubvariety b α ∧ P L) ∧ ¬ L.submodule ≤ H} ≃
        Σ L' : {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit},
          {q : H ⧸ L'.val.submodule // P (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val q).val} :=
      ⟨fun L ↦
          let L' := mkL' L.val L.property.2
          let q := (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L').symm ⟨L.val, L.property.2, rfl⟩
          have hq : (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L' q).val = L.val :=
            congrArg Subtype.val ((fiberLiftEquiv (Nat.succ_pos ℓ') b hm L').apply_symm_apply _)
          ⟨⟨L', (mem_schubertSubvariety_iff_comap_init (Nat.succ_pos ℓ') b α hlast hk_mem hk_max
            hm L' rfl).mp L.property.1.1⟩, ⟨q, hq.symm ▸ L.property.1.2⟩⟩,
       fun s ↦
          let res := fiberLiftEquiv (Nat.succ_pos ℓ') b hm s.1.val s.2.val
          ⟨res.val, ⟨(mem_schubertSubvariety_iff_comap_init (Nat.succ_pos ℓ') b α hlast hk_mem
            hk_max hm s.1.val res.property.2).mpr s.1.property, s.2.property⟩, res.property.1⟩,
       fun L ↦ by
          dsimp only
          have h : (fiberLiftEquiv (Nat.succ_pos ℓ') b hm (mkL' L.val L.property.2)
              ((fiberLiftEquiv (Nat.succ_pos ℓ') b hm (mkL' L.val L.property.2)).symm
                ⟨L.val, L.property.2, rfl⟩)).val = L.val :=
            congrArg Subtype.val
              ((fiberLiftEquiv (Nat.succ_pos ℓ') b hm (mkL' L.val L.property.2)).apply_symm_apply
                ⟨L.val, L.property.2, rfl⟩)
          exact Subtype.ext h,
       fun ⟨⟨L', hL'⟩, ⟨q, hq⟩⟩ ↦ by
          dsimp only; let res := fiberLiftEquiv (Nat.succ_pos ℓ') b hm L' q
          have hgen : ∀ (M : Grassmannian K ℓ' H)
              (hM : res.val.submodule.comap H.subtype = M.submodule) (hEq : M = L')
              (hMmem : M ∈ schubertSubvariety b' αInit) (hp : P (fiberLiftEquiv (Nat.succ_pos ℓ')
                b hm M ((fiberLiftEquiv (Nat.succ_pos ℓ') b hm M).symm
                  ⟨res.val, res.property.1, hM⟩)).val),
              (⟨⟨M, hMmem⟩, ⟨(fiberLiftEquiv (Nat.succ_pos ℓ') b hm M).symm
                  ⟨res.val, res.property.1, hM⟩,
                hp⟩⟩ : Σ L' : {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit},
                  {q : H ⧸ L'.val.submodule //
                    P (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val q).val}) =
                ⟨⟨L', hL'⟩, ⟨q, hq⟩⟩ := by
            rintro M hM rfl _ _
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext
              ((fiberLiftEquiv (Nat.succ_pos ℓ') b hm M).symm_apply_apply q)))
          exact hgen (mkL' res.val res.property.1) rfl (Grassmannian.ext res.property.2) _ _⟩
    have : ∀ i : {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit},
        Fintype {q : H ⧸ i.val.submodule //
          P (fiberLiftEquiv (Nat.succ_pos ℓ') b hm i.val q).val} :=
      fun i ↦
        have : Finite (H ⧸ i.val.submodule) :=
          Finite.of_surjective _ (Submodule.mkQ_surjective i.val.submodule)
        Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm
  · let eH := subtypeLeEquiv H (ℓ' + 1)
    have e : {L : Grassmannian K (ℓ' + 1) V //
          (L ∈ schubertSubvariety b α ∧ P L) ∧ L.submodule ≤ H} ≃
        {L'' : Grassmannian K (ℓ' + 1) H //
          L'' ∈ schubertSubvariety b' α' ∧ P (L''.map H.subtype H.injective_subtype)} :=
      ⟨fun L ↦
          have hmap : (eH ⟨L.val, L.property.2⟩).map H.subtype H.injective_subtype = L.val := by
            rw [← coe_subtypeLeEquiv_symm_apply H (ℓ' + 1)]
            exact congrArg Subtype.val (eH.symm_apply_apply ⟨L.val, L.property.2⟩)
          ⟨eH ⟨L.val, L.property.2⟩,
            (mem_schubertSubvariety_dropTail_iff (Nat.succ_pos ℓ') b α hlast
              hk_mem hk_max hm _).mpr (hmap.symm ▸ L.property.1.1), hmap.symm ▸ L.property.1.2⟩,
       fun L'' ↦
          have hcoe : (eH.symm L''.val : Grassmannian K (ℓ' + 1) V) =
              L''.val.map H.subtype H.injective_subtype :=
                coe_subtypeLeEquiv_symm_apply H (ℓ' + 1) L''.val
          ⟨(eH.symm L''.val).val, ⟨hcoe ▸ (mem_schubertSubvariety_dropTail_iff (Nat.succ_pos ℓ') b α
            hlast hk_mem hk_max hm L''.val).mp L''.property.1, hcoe ▸ L''.property.2⟩,
            (eH.symm L''.val).property⟩,
       fun L ↦ by
         dsimp only
         have h : (eH.symm (eH ⟨L.val, L.property.2⟩)).val = L.val :=
           congrArg Subtype.val (eH.symm_apply_apply ⟨L.val, L.property.2⟩)
         exact Subtype.ext h,
       fun L'' ↦ Subtype.ext (eH.apply_symm_apply L''.val)⟩
    exact Nat.card_congr e

lemma exists_disjoint_flag_chain {H : Type*} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] (W' : Submodule K H) {n : ℕ} (E : Fin n → Submodule K H)
    (hE_mono : Monotone E)
    (hdim : ∀ j : Fin n, j.val + Module.finrank K ↥(W' ⊓ E j) < Module.finrank K (E j)) :
    ∀ (r : ℕ) (hr : r ≤ n), ∃ U : Submodule K H,
      U ⊓ W' = ⊥ ∧ Module.finrank K U = r ∧
      (∀ _ : 0 < r, U ≤ E ⟨r - 1, by omega⟩) ∧
      (∀ j : Fin n, j.val < r → j.val + 1 ≤ Module.finrank K ↥(U ⊓ E j)) := by
  intro r hr; induction r with
  | zero => exact ⟨⊥, bot_inf_eq _, finrank_bot _ _, fun h ↦ by omega, fun _ h ↦ by omega⟩
  | succ r ih =>
    obtain ⟨U, hUW', hUfin, hUle, hUmeet⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, hr⟩
    have hUE : U ≤ E j₀ := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact (Submodule.finrank_eq_zero.mp hUfin).le.trans bot_le
      · exact (hUle hpos).trans (hE_mono (Fin.le_iff_val_le_val.mpr (by dsimp [j₀]; omega)))
    let A : Submodule K H := U ⊔ (W' ⊓ E j₀)
    have hAfin : Module.finrank K A < Module.finrank K (E j₀) := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (W' ⊓ E j₀)
      have hlt := hdim j₀; rw [hUfin] at hadd; dsimp only [A, j₀] at hadd hlt ⊢; omega
    obtain ⟨v, hvE, hvA⟩ := exists_mem_notMem_of_lt
      (lt_of_le_of_ne (sup_le hUE inf_le_right : A ≤ E j₀) fun heq ↦ by
        change Module.finrank K ↥(U ⊔ (W' ⊓ E j₀)) < Module.finrank K (E j₀) at hAfin
        rw [heq] at hAfin; exact Nat.lt_irrefl _ hAfin)
    have hvU : v ∉ U := fun h ↦ hvA (Submodule.mem_sup_left h)
    let U' : Submodule K H := U ⊔ K ∙ v
    have hU'fin : Module.finrank K U' = r + 1 := by rw [finrank_sup_span_singleton U hvU, hUfin]
    have hU'E : U' ≤ E j₀ := sup_le hUE ((Submodule.span_singleton_le_iff_mem _ _).mpr hvE)
    have hU'W' : U' ⊓ W' = ⊥ := eq_bot_iff.mpr fun x ⟨hxU', hxW'⟩ ↦ by
      rcases Submodule.mem_sup.mp hxU' with ⟨u, huU, y, hyV, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyV with ⟨t, rfl⟩
      by_cases ht : t = 0
      · rw [ht, zero_smul, add_zero] at hxW' ⊢
        have : u ∈ U ⊓ W' := ⟨huU, hxW'⟩; rwa [hUW'] at this
      · exfalso
        have hwE : u + t • v ∈ W' ⊓ E j₀ :=
          ⟨hxW', (E j₀).add_mem (hUE huU) ((E j₀).smul_mem t hvE)⟩
        have hv_mem : t⁻¹ • ((u + t • v) - u) ∈ A :=
          A.smul_mem t⁻¹ (A.sub_mem (Submodule.mem_sup_right hwE) (Submodule.mem_sup_left huU))
        rw [add_sub_cancel_left, inv_smul_smul₀ ht] at hv_mem; exact hvA hv_mem
    refine ⟨U', hU'W', hU'fin, fun _ ↦ hU'E, fun j hj ↦ ?_⟩
    by_cases hjr : j.val < r
    · exact (hUmeet j hjr).trans (Submodule.finrank_mono (inf_le_inf_right _ le_sup_left))
    · have hj_eq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
      rw [hj_eq, inf_eq_left.mpr hU'E, hU'fin]

end Helpers

/-! ### 2. Xiang / Ghorpade–Singh Lower Bound -/

section LowerBound

universe u
variable {K : Type*} [Field K]

private theorem card_not_wedgeAnnihilates_ge_aux [Fintype K] :
    ∀ m : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module K V] {ℓ : ℕ}
      (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) {z : ⋀[K]^(m - ℓ) V},
      (∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L) →
      Fintype.card K ^ schubertDim α ≤
        Nat.card {L : Grassmannian K ℓ V //
          L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ ℓ b α z hne
    have : FiniteDimensional K V := Module.Finite.of_basis b
    have : Finite V := Module.finite_of_finite K
    have hℓm : ℓ ≤ m := le_of_orderEmbedding α
    have hfinV : Module.finrank K V = m :=
      (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
    by_cases htriv : ℓ = 0 ∨ ℓ = m
    · have hdim0 : schubertDim α = 0 := by
        rcases htriv with rfl | rfl
        · exact schubertDim_zero_left α
        · rw [schubertDim_def]; simp [orderEmbedding_fin_apply_eq]
      rw [hdim0, pow_zero]; exact natCard_pos_of_exists hne
    push Not at htriv
    have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero htriv.1
    have hℓlt : ℓ < m := lt_of_le_of_ne hℓm htriv.2
    have hm : 1 ≤ m := by omega
    let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓpos Nat.one_pos⟩
    by_cases htrunc : (α lastIdx : ℕ) + 1 < m
    · let r := (α lastIdx : ℕ) + 1
      let bU := truncatedFlagBasis b hℓpos α; let αU := truncatedSchubertIndex hℓpos α
      have hℓr : ℓ ≤ r := by
        have := val_le_orderEmbedding_apply α lastIdx; dsimp only [r, lastIdx] at this ⊢; omega
      obtain ⟨zU, hzU⟩ := exists_wedgeAnnihilates_map_iff b bU hℓr hℓm z
      obtain ⟨e⟩ := card_truncated_equiv hℓpos b α (fun L ↦ ¬ WedgeAnnihilates z L)
        (fun L' ↦ ¬ WedgeAnnihilates zU L') (fun L' ↦ not_congr (hzU L'))
      rcases hne with ⟨L, hL, hwa⟩
      have hneU : ∃ L' ∈ schubertSubvariety bU αU, ¬ WedgeAnnihilates zU L' :=
        ⟨(e.symm ⟨L, hL, hwa⟩).val, (e.symm ⟨L, hL, hwa⟩).property.1,
          (e.symm ⟨L, hL, hwa⟩).property.2⟩
      have hdim_eq : schubertDim αU = schubertDim α := by
        simp only [schubertDim_def, αU, val_truncatedSchubertIndex]
      rw [← Nat.card_congr e, ← hdim_eq]; exact ih r htrunc bU αU hneU
    have hlast : (α lastIdx : ℕ) = m - 1 := by have := (α lastIdx).isLt; omega
    by_cases hempty : schubertBlockEnds α = ∅
    · have htop := schubertIndex_eq_top_of_blockEnds_empty hℓpos α hlast hempty
      have hz0 : z ≠ 0 := fun h ↦ by
        rcases hne with ⟨L, _, hwa⟩; exact hwa (h ▸ wedgeAnnihilates_zero L)
      have hcard_univ : Nat.card {L : Grassmannian K ℓ V //
          L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
          Nat.card {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} := by
        rw [htop, schubertSubvariety_top]
        exact Nat.card_congr ⟨fun x ↦ ⟨x.val, x.property.2⟩, fun x ↦ ⟨x.val, trivial, x.property⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcard_univ, htop, schubertDim_topSchubertIndex]
      exact card_not_wedgeAnnihilates_ge hℓpos (hfinV.symm ▸ hℓlt) (by omega) hz0
    have hne_blk : (schubertBlockEnds α).Nonempty := Finset.ne_empty_iff_nonempty.mp hempty
    let k : Fin ℓ := (schubertBlockEnds α).max' hne_blk
    have hk_mem : k ∈ schubertBlockEnds α := Finset.max'_mem _ hne_blk
    have hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k := fun j hj ↦ Finset.le_max' _ j hj
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero htriv.1
    let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let b' := initFlagBasis b hm
    let α' := dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max
    let αInit := initIndex (Nat.succ_pos ℓ') α hlast
    have : FiniteDimensional K H := Module.Finite.of_basis b'
    have : Finite H := Module.finite_of_finite K
    have hfinH : Module.finrank K H = m - 1 :=
      (Module.finrank_eq_card_basis b').trans (Fintype.card_fin (m - 1))
    let q := Fintype.card K; have hq_ge : 2 ≤ q := Fintype.one_lt_card
    classical
    let AInit := {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit}
    let B' := {L'' : Grassmannian K (ℓ' + 1) H //
      L'' ∈ schubertSubvariety b' α' ∧
        ¬ WedgeAnnihilates z (L''.map H.subtype H.injective_subtype)}
    cases nonempty_fintype AInit; cases nonempty_fintype B'
    let S₁ := ∑ L' : AInit, Nat.card {x : H ⧸ L'.val.submodule //
      ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val}
    let S₂ := Nat.card B'
    have hsplit : Nat.card {L : Grassmannian K (ℓ' + 1) V //
        L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} = S₁ + S₂ :=
      card_split_initFlag b α hlast hk_mem hk_max hm (fun L ↦ ¬ WedgeAnnihilates z L)
    obtain ⟨zInit, hfib⟩ := fiber_linear_analysis hm hℓm b z
    choose fBar a hfBar_lift ha_init hfBar_ext using hfib
    have hfib_quot : ∀ (L' : Grassmannian K ℓ' H) (x : H ⧸ L'.submodule),
        WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L' x).val ↔
          fBar L' x + a L' = 0 := fun L' x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | _ c => rw [fiberLiftEquiv_mk]; exact hfBar_lift L' c
    have hfinQ : ∀ L' : Grassmannian K ℓ' H,
        Module.finrank K (H ⧸ L'.submodule) = m - (ℓ' + 1) := fun L' ↦ by
      have := Submodule.finrank_quotient_add_finrank L'.submodule
      rw [L'.finrank_submodule, hfinH] at this; omega
    have hker_comp : ∀ L' : Grassmannian K ℓ' H,
        L'.submodule ≤ LinearMap.ker ((fBar L').comp L'.submodule.mkQ) := fun L' v hv ↦ by
      simp [(Submodule.Quotient.mk_eq_zero L'.submodule).mpr hv]
    have hf_comp_ne : ∀ {L' : Grassmannian K ℓ' H}, fBar L' ≠ 0 →
        (fBar L').comp L'.submodule.mkQ ≠ 0 := fun {L'} hne0 h0 ↦ hne0 (by
      ext x; exact LinearMap.congr_fun h0 x)
    by_cases hS₂0 : S₂ = 0
    · have hfBar_zero : ∀ L' : Grassmannian K ℓ' H,
          L' ∈ schubertSubvariety b' αInit → fBar L' = 0 := fun L' hL' ↦ by
        by_contra hne0
        have hpos : 0 < Nat.card {L'' : Grassmannian K (ℓ' + 1) H //
            L'.submodule ≤ L''.submodule ∧
            ¬ L''.submodule ≤ LinearMap.ker ((fBar L').comp L'.submodule.mkQ)} := by
          rw [card_extensions_not_le_ker L' (hf_comp_ne hne0) (hker_comp L')]; positivity
        obtain ⟨⟨L'', hle, hnotker⟩⟩ := (Nat.card_pos_iff.mp hpos).1
        have : 0 < S₂ := natCard_pos_of_exists ⟨L'', mem_schubertSubvariety_dropTail_of_init_le
          (Nat.succ_pos ℓ') b α hlast hk_mem hk_max hm hL' hle,
          mt (hfBar_ext L' L'' hle).mp hnotker⟩; omega
      have hterm : ∀ L' : AInit, Nat.card {x : H ⧸ L'.val.submodule //
          ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val} =
          if ¬ WedgeAnnihilates zInit L'.val then q ^ (m - (ℓ' + 1)) else 0 := fun L' ↦ by
        simp only [hfib_quot, hfBar_zero L'.val L'.property, LinearMap.zero_apply, zero_add]
        by_cases hwa : WedgeAnnihilates zInit L'.val
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h hwa).elim)]
          simp [(ha_init L'.val).mpr hwa]
        · have ha0 : a L'.val ≠ 0 := mt (ha_init L'.val).mp hwa
          let _ : FiniteDimensional K (H ⧸ L'.val.submodule) :=
            Module.Finite.quotient K L'.val.submodule
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hwa).elim),
            Nat.card_congr ⟨Subtype.val, fun x ↦ ⟨x, ha0⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
            natCard_module_eq_pow_finrank (K := K), hfinQ]
      have hS₁_prod : S₁ = Nat.card {L' : Grassmannian K ℓ' H //
            L' ∈ schubertSubvariety b' αInit ∧ ¬ WedgeAnnihilates zInit L'} *
            q ^ (m - (ℓ' + 1)) := by
        dsimp only [S₁]; simp_rw [hterm]
        rw [sum_ite_const_eq_mul_card]
        congr 1
        exact Nat.card_congr
          ⟨fun x ↦ ⟨x.val.val, x.val.property, x.property⟩,
           fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hne_init : ∃ L' ∈ schubertSubvariety b' αInit, ¬ WedgeAnnihilates zInit L' := by
        have hpos : 0 < S₁ := by
          have h0 := natCard_pos_of_exists hne
          rw [hsplit, hS₂0, add_zero] at h0
          exact h0
        rw [hS₁_prod] at hpos
        obtain ⟨⟨L', hL', hwa'⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_right hpos)).1
        exact ⟨L', hL', hwa'⟩
      rw [hsplit, hS₂0, add_zero, hS₁_prod,
        schubertDim_eq_init_add (Nat.succ_pos ℓ') α hlast, pow_add]
      exact Nat.mul_le_mul_right _ (ih (m - 1) (by omega) b' αInit hne_init)
    · have hS₂_pos : 0 < S₂ := Nat.pos_of_ne_zero hS₂0
      obtain ⟨z', hz'⟩ := exists_wedgeAnnihilates_map_iff b b' (by omega) hℓm z
      have hS₂_z' : S₂ = Nat.card {L'' : Grassmannian K (ℓ' + 1) H //
          L'' ∈ schubertSubvariety b' α' ∧ ¬ WedgeAnnihilates z' L''} :=
        Nat.card_congr
          ⟨fun x ↦ ⟨x.val, x.property.1, fun h ↦ x.property.2 ((hz' x.val).mpr h)⟩,
           fun x ↦ ⟨x.val, x.property.1, fun h ↦ x.property.2 ((hz' x.val).mp h)⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hne' : ∃ L'' ∈ schubertSubvariety b' α', ¬ WedgeAnnihilates z' L'' := by
        rw [hS₂_z'] at hS₂_pos
        obtain ⟨⟨L'', hL'', hwa⟩⟩ := (Nat.card_pos_iff.mp hS₂_pos).1; exact ⟨L'', hL'', hwa⟩
      have hih' : q ^ schubertDim α' ≤ S₂ := hS₂_z' ▸ ih (m - 1) (by omega) b' α' hne'
      let F₁ := {L' : AInit // fBar L'.val ≠ 0}
      have hS₁_lb : (q - 1) * q ^ (m - ℓ' - 2) * Nat.card F₁ ≤ S₁ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm _ (Finset.card _),
          ← smul_eq_mul, ← Finset.sum_const]
        calc ∑ L' ∈ Finset.univ.filter (fun L' : AInit ↦ fBar L'.val ≠ 0),
              (q - 1) * q ^ (m - ℓ' - 2)
            = ∑ L' ∈ Finset.univ.filter (fun L' : AInit ↦ fBar L'.val ≠ 0),
              Nat.card {x : H ⧸ L'.val.submodule //
                ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val} := by
              refine Finset.sum_congr rfl fun L' hL' ↦ ?_; simp_rw [hfib_quot]
              rw [card_affine_ne_zero_of_ne_zero (Finset.mem_filter.mp hL').2 (a L'.val), hfinQ]
              congr 2
          _ ≤ S₁ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      let R : AInit → B' → Prop := fun L' L'' ↦ L'.val.submodule ≤ L''.val.submodule
      have hleft : Nat.card {p : AInit × B' // R p.1 p.2} = Nat.card F₁ * q ^ (m - ℓ' - 2) := by
        rw [natCard_prod_subtype_eq_sum_left]
        have hterm : ∀ L' : AInit, Nat.card {L'' : B' // R L' L''} =
            if fBar L'.val ≠ 0 then q ^ (m - ℓ' - 2) else 0 := fun L' ↦ by
          split_ifs with hne0
          · have e : {L'' : B' // R L' L''} ≃ {L'' : Grassmannian K (ℓ' + 1) H //
                L'.val.submodule ≤ L''.submodule ∧
                ¬ L''.submodule ≤ LinearMap.ker ((fBar L'.val).comp L'.val.submodule.mkQ)} :=
              ⟨fun x ↦ ⟨x.val.val, x.property,
                  mt (hfBar_ext L'.val x.val.val x.property).mpr x.val.property.2⟩,
               fun x ↦ ⟨⟨x.val, mem_schubertSubvariety_dropTail_of_init_le (Nat.succ_pos ℓ') b α
                  hlast hk_mem hk_max hm L'.property x.property.1,
                  mt (hfBar_ext L'.val x.val x.property.1).mp x.property.2⟩, x.property.1⟩,
               fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [Nat.card_congr e, card_extensions_not_le_ker L'.val (hf_comp_ne hne0)
              (hker_comp L'.val), hfinH]; congr 1; omega
          · push Not at hne0
            exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨L'', hle⟩ ↦ by
              apply L''.property.2; rw [hfBar_ext L'.val L''.val hle, hne0]; intro v _; simp⟩)
        simp_rw [hterm]; exact sum_ite_const_eq_mul_card _ _
      have hright : qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂ ≤
          Nat.card {p : AInit × B' // R p.1 p.2} := by
        rw [natCard_prod_subtype_eq_sum_right, show S₂ = Nat.card B' from rfl,
          Nat.card_eq_fintype_card, mul_comm _ (Fintype.card B'), ← smul_eq_mul,
          ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_le_sum fun L'' _ ↦ ?_
        rw [Nat.card_congr (show {L' : AInit // R L' L''} ≃ {L' : Grassmannian K ℓ' H //
            L' ∈ schubertSubvariety b' αInit ∧ L'.submodule ≤ L''.val.submodule} from
          ⟨fun x ↦ ⟨x.val.val, x.val.property, x.property⟩,
           fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩)]
        exact (card_init_le_of_mem_dropTail (Nat.succ_pos ℓ') b α hlast hk_mem hk_max hm
          L''.property.1).1
      have hS₁_ge : (q - 1) * qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂ ≤ S₁ :=
        calc (q - 1) * qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂
            = (q - 1) * (qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂) := by ring
          _ ≤ (q - 1) * (Nat.card F₁ * q ^ (m - ℓ' - 2)) :=
              Nat.mul_le_mul_left _ (hright.trans_eq hleft)
          _ = (q - 1) * q ^ (m - ℓ' - 2) * Nat.card F₁ := by ring
          _ ≤ S₁ := hS₁_lb
      have htot : q ^ ((ℓ' + 1) - (k.val + 1)) * S₂ ≤ S₁ + S₂ := by
        rw [← mul_sub_one_qBinom_add_one (by omega : 1 ≤ q) ((ℓ' + 1) - (k.val + 1))]
        calc ((q - 1) * qBinom q ((ℓ' + 1) - (k.val + 1)) 1 + 1) * S₂
            = (q - 1) * qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂ + S₂ := by ring
          _ ≤ S₁ + S₂ := Nat.add_le_add_right hS₁_ge S₂
      rw [hsplit, schubertDim_eq_dropTail_add (Nat.succ_pos ℓ') α hlast hk_mem hk_max, pow_add,
        mul_comm]
      exact (Nat.mul_le_mul_left _ hih').trans htot

/-- **Xiang (2008, Theorem 2) / Ghorpade–Singh (2018, Theorem 3.6), non-vanishing form**:
any exterior `(m - ℓ)`-vector `z` that does not wedge-annihilate the entire Schubert subvariety
`Ω_α(b)` fails to wedge-annihilate at least `|K|^(schubertDim α)` planes in `Ω_α(b)`. -/
theorem card_not_wedgeAnnihilates_schubertSubvariety_ge [Fintype K]
    {V : Type*} [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) {z : ⋀[K]^(m - ℓ) V}
    (hne : ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L) :
    Fintype.card K ^ schubertDim α ≤
      Nat.card {L : Grassmannian K ℓ V //
        L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} :=
  card_not_wedgeAnnihilates_ge_aux m b α hne

end LowerBound

end Grassmannian
