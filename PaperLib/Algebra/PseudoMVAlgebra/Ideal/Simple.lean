module

public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient

import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection

/-!
# Simple Pseudo MV-Algebras, Hölder's Commutativity & Real Embedding, and Subdirect Semisimplicity

This module establishes the simplicity characterization, Hölder's commutativity and real
unit-interval embedding theorems, and the Chang–Belluce–Di Nola subdirect semisimplicity theorem
for Georgescu–Iorgulescu pseudo MV-algebras (`PseudoMVAlgebra`).

## Main declarations

- `PseudoMVAlgebra.isSimplePseudoMV_iff_isArchimedean_and_isChain`: `M` is simple if and only if
  `M` is an Archimedean pseudo MV-chain.
- `PseudoMVAlgebra.add_comm_of_isArchimedean_and_isChain`,
  `PseudoMVAlgebra.IsSimplePseudoMV.add_comm`, `PseudoMVAlgebra.IsSimplePseudoMV.toMVAlgebra`:
  Hölder's commutativity theorem (every Archimedean pseudo MV-chain — and hence every simple
  pseudo MV-algebra — has commutative addition `⊕` and upgrades to a Chang `MVAlgebra`).
- `PseudoMVAlgebra.IsSimplePseudoMV.existsUnique_realUnitIntervalHom`,
  `PseudoMVAlgebra.IsSimplePseudoMV.realUnitIntervalHom`,
  `PseudoMVAlgebra.IsSimplePseudoMV.realUnitIntervalHom_injective`,
  `PseudoMVIdeal.existsUnique_quotient_realUnitIntervalHom`,
  `PseudoMVIdeal.quotientRealUnitIntervalHom`: Hölder's real embedding into
  `UnitIntervalPseudoMV ℝ (1 : ℝ)` for simple pseudo MV-algebras and normal maximal quotients.
- `PseudoMVAlgebra.normalMaximalRealEvalHom`,
  `PseudoMVAlgebra.normalMaximalRealEvalHom_injective_of_sInf_eq_bot`,
  `PseudoMVAlgebra.normalMaximalRealEvalHom_injective_of_add_comm_of_isSemisimple`:
  Chang–Belluce–Di Nola subdirect product embedding into
  $\prod_{I \in \mathcal{M}(M) \cap \mathcal{N}(M)} \Gamma(\mathbb{R}, 1)$ whenever
  $\bigcap (\mathcal{M}(M) \cap \mathcal{N}(M)) = \{0\}$ (in particular for every commutative
  semisimple pseudo MV-algebra).
-/

@[expose] public section

section SimplicityCriterion

namespace PseudoMVAlgebra

variable {M : Type*} [PseudoMVAlgebra M]

/-- Every simple pseudo MV-algebra is a pseudo MV-chain. -/
theorem IsSimplePseudoMV.isPseudoMVChain (hM : IsSimplePseudoMV M) : IsPseudoMVChain M := by
  have hmax : (⊥ : PseudoMVIdeal M).IsMaximal :=
    (isSimplePseudoMV_iff_isMaximal_bot M).mp hM
  have hp : (⊥ : PseudoMVIdeal M).IsPrime := hmax.isPrime
  rw [PseudoMVIdeal.isPrime_iff_pSubL_mem_or] at hp
  refine ⟨nontrivial_iff_one_ne_zero.mp hM.nontrivial, fun x y ↦ ?_⟩
  rcases hp.2 x y with h₁ | h₂
  · rw [PseudoMVIdeal.mem_bot, pSubL_def, ← le_iff_pMul_pNegL_eq_zero] at h₁
    exact Or.inl h₁
  · rw [PseudoMVIdeal.mem_bot, pSubL_def, ← le_iff_pMul_pNegL_eq_zero] at h₂
    exact Or.inr h₂

/-- Every simple pseudo MV-algebra is Archimedean. -/
theorem IsSimplePseudoMV.isArchimedeanPseudoMV (hM : IsSimplePseudoMV M) :
    IsArchimedeanPseudoMV M := by
  intro x hx
  by_contra hx0
  have hnotbot : PseudoMVIdeal.principal x ≠ ⊥ := by
    intro hbot
    have hmem : x ∈ (⊥ : PseudoMVIdeal M) := hbot ▸ PseudoMVIdeal.mem_principal_self x
    exact hx0 (PseudoMVIdeal.mem_bot.mp hmem)
  have htop : PseudoMVIdeal.principal x = ⊤ :=
    (hM.eq_bot_or_eq_top (PseudoMVIdeal.principal x)).resolve_left hnotbot
  obtain ⟨n, hn⟩ : (1 : M) ∈ PseudoMVIdeal.principal x := htop ▸ PseudoMVIdeal.mem_top 1
  have hle : n • x ≤ pNegL x :=
    (isInfinitesimal_iff_forall_nsmul_le_pNegL x).mp hx n
  have h1le : (1 : M) ≤ pNegL x := hn.trans hle
  have hx_eq : pNegL x = 1 := (one_le_iff _).mp h1le
  exact hx0 ((pNegL_eq_one_iff x).mp hx_eq)

/-- **Simplicity Criterion**: a pseudo MV-algebra `M` is simple if and only if `M` is an
Archimedean pseudo MV-chain. -/
theorem isSimplePseudoMV_iff_isArchimedean_and_isChain :
    IsSimplePseudoMV M ↔ IsArchimedeanPseudoMV M ∧ IsPseudoMVChain M := by
  refine ⟨fun hM ↦ ⟨hM.isArchimedeanPseudoMV, hM.isPseudoMVChain⟩, fun ⟨hArch, hChain⟩ ↦ ?_⟩
  refine ⟨hChain.nontrivial, fun I ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    rw [PseudoMVIdeal.eq_top_iff_one_mem]
    have hex : ∃ a ∈ I, a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hbot (le_antisymm (fun x hx ↦ PseudoMVIdeal.mem_bot.mpr (hall x hx)) bot_le)
    obtain ⟨a, haI, ha0⟩ := hex
    have hnotInf : ¬ IsInfinitesimal a := fun hinf ↦ ha0 (hArch hinf)
    rw [isInfinitesimal_iff_forall_nsmul_le_pNegL] at hnotInf
    push Not at hnotInf
    obtain ⟨n, hn⟩ := hnotInf
    have hle : pNegL a ≤ n • a := (hChain.le_total (n • a) (pNegL a)).resolve_left hn
    have h1 : (1 : M) ≤ (n + 1) • a := by
      calc (1 : M) = pNegL a + a := (pNegL_add_self a).symm
        _ ≤ n • a + a := add_mono hle le_rfl
        _ = (n + 1) • a := (succ_nsmul a n).symm
    exact I.mem_of_le h1 (nsmul_mem haI (n + 1))

end PseudoMVAlgebra

end SimplicityCriterion

section HolderCommutativity

namespace PseudoMVAlgebra

variable {M : Type*} [PseudoMVAlgebra M]

private lemma exists_nsmul_sandwich_of_pos (hArch : IsArchimedeanPseudoMV M)
    (hChain : IsPseudoMVChain M) {w : M} (hw : 0 < w) (g : M) :
    ∃ k : ℕ, k • w ≤ g ∧ (g < (k + 1) • w ∨ (k + 1) • w = 1) := by
  let _ : LinearOrder M := hChain.toLinearOrder
  have hnotInf : ¬ IsInfinitesimal w := fun hinf ↦ hw.ne' (hArch hinf)
  rw [isInfinitesimal_iff_forall_nsmul_le_pNegL] at hnotInf
  push Not at hnotInf
  obtain ⟨N, hN⟩ := hnotInf
  have hN1 : (N + 1) • w = 1 := by
    apply le_antisymm (le_one _)
    calc (1 : M) = pNegL w + w := (pNegL_add_self w).symm
      _ ≤ N • w + w := add_mono hN.le le_rfl
      _ = (N + 1) • w := (succ_nsmul w N).symm
  have haux : ∀ m : ℕ, (g < m • w ∨ m • w = 1) →
      ∃ k : ℕ, k • w ≤ g ∧ (g < (k + 1) • w ∨ (k + 1) • w = 1) := by
    intro m hm
    induction m with
    | zero =>
      rw [zero_nsmul] at hm
      rcases hm with hlt | h01
      · exact absurd hlt (not_lt_of_ge (zero_le g))
      · exact absurd h01.symm hChain.one_ne_zero
    | succ m ih =>
      by_cases hmg : m • w ≤ g
      · exact ⟨m, hmg, hm⟩
      · exact ih (Or.inl (lt_of_not_ge hmg))
  exact haux (N + 1) (Or.inr hN1)

private lemma eq_nsmul_of_least_pos (hArch : IsArchimedeanPseudoMV M)
    (hChain : IsPseudoMVChain M) {e : M} (he : 0 < e)
    (hmin : ∀ z : M, 0 < z → e ≤ z) (g : M) :
    ∃ k : ℕ, g = k • e := by
  let _ : LinearOrder M := hChain.toLinearOrder
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_nsmul_sandwich_of_pos hArch hChain he g
  by_cases hge : g = k • e
  · exact ⟨k, hge⟩
  · have hgt : k • e < g := lt_of_le_of_ne hk_lo (Ne.symm hge)
    set d := pMul (pNegR (k • e)) g
    have hsum : k • e + d = g := add_pMul_pNegR_of_le hk_lo
    have hd_pos : 0 < d := by
      refine lt_of_le_of_ne (zero_le d) fun hd0 ↦ hgt.ne ?_
      simpa [← hd0] using hsum
    have hed : e ≤ d := hmin d hd_pos
    have hg_ge : (k + 1) • e ≤ g := by
      calc (k + 1) • e = k • e + e := succ_nsmul e k
        _ ≤ k • e + d := add_mono le_rfl hed
        _ = g := hsum
    rcases hk_hi with hlt | h1
    · exact absurd hg_ge (not_le_of_gt hlt)
    · exact ⟨k + 1, le_antisymm ((le_one g).trans_eq h1.symm) hg_ge⟩

private lemma exists_pos_two_nsmul_lt_of_dense (hChain : IsPseudoMVChain M)
    (hdense : ∀ v : M, 0 < v → ∃ z : M, 0 < z ∧ z < v) {u : M} (hu : 0 < u) :
    ∃ w : M, 0 < w ∧ 2 • w < u := by
  let _ : LinearOrder M := hChain.toLinearOrder
  have hhalf : ∀ {v : M}, 0 < v → ∃ y : M, 0 < y ∧ 2 • y ≤ v := by
    intro v hv
    obtain ⟨z, hz0, hzv⟩ := hdense v hv
    set d := pMul (pNegR z) v
    have hzd : z + d = v := add_pMul_pNegR_of_le hzv.le
    have hd0 : 0 < d := by
      refine lt_of_le_of_ne (zero_le d) fun h0 ↦ hzv.ne ?_
      simpa [← h0] using hzd
    refine ⟨z ⊓ d, lt_min hz0 hd0, ?_⟩
    calc 2 • (z ⊓ d) = (z ⊓ d) + (z ⊓ d) := two_nsmul _
      _ ≤ z + d := add_mono inf_le_left inf_le_right
      _ = v := hzd
  obtain ⟨y, hy0, hy2⟩ := hhalf hu
  obtain ⟨z, hz0, hzy⟩ := hdense y hy0
  obtain ⟨w, hw0, hw2⟩ := hhalf hz0
  refine ⟨w, hw0, hw2.trans_lt (hzy.trans_le (le_trans ?_ hy2))⟩
  rw [two_nsmul]
  exact le_add_right y y

/-- **Hölder's Commutativity Theorem for Pseudo MV-Algebras**: every Archimedean pseudo MV-chain
has commutative truncated addition `x + y = y + x` for all `x, y : M`. -/
theorem add_comm_of_isArchimedean_and_isChain (hArch : IsArchimedeanPseudoMV M)
    (hChain : IsPseudoMVChain M) (x y : M) : x + y = y + x := by
  let _ : LinearOrder M := hChain.toLinearOrder
  by_cases hleast : ∃ e : M, 0 < e ∧ ∀ z : M, 0 < z → e ≤ z
  · obtain ⟨e, he0, hmin⟩ := hleast
    obtain ⟨m, rfl⟩ := eq_nsmul_of_least_pos hArch hChain he0 hmin x
    obtain ⟨n, rfl⟩ := eq_nsmul_of_least_pos hArch hChain he0 hmin y
    rw [← add_nsmul, ← add_nsmul, Nat.add_comm]
  · have hdense : ∀ v : M, 0 < v → ∃ z : M, 0 < z ∧ z < v := by
      intro v hv
      push Not at hleast
      exact hleast v hv
    have hle_comm : ∀ a b : M, a + b ≤ b + a := by
      intro a b
      by_contra hlt
      push Not at hlt
      set u := pMul (pNegR (b + a)) (a + b)
      have hbu : (b + a) + u = a + b := add_pMul_pNegR_of_le hlt.le
      have hu_pos : 0 < u := by
        refine lt_of_le_of_ne (zero_le u) fun hu0 ↦ hlt.ne ?_
        simpa [← hu0] using hbu
      obtain ⟨w, hw0, hw2⟩ := exists_pos_two_nsmul_lt_of_dense hChain hdense hu_pos
      obtain ⟨m, hm_lo, hm_hi⟩ := exists_nsmul_sandwich_of_pos hArch hChain hw0 a
      obtain ⟨n, hn_lo, hn_hi⟩ := exists_nsmul_sandwich_of_pos hArch hChain hw0 b
      have ha_hi : a ≤ (m + 1) • w := by
        rcases hm_hi with h | h
        · exact h.le
        · exact (le_one a).trans_eq h.symm
      have hb_hi : b ≤ (n + 1) • w := by
        rcases hn_hi with h | h
        · exact h.le
        · exact (le_one b).trans_eq h.symm
      have hab_le : a + b ≤ (b + a) + 2 • w := by
        calc a + b ≤ (m + 1) • w + (n + 1) • w := add_mono ha_hi hb_hi
          _ = ((m + 1) + (n + 1)) • w := (add_nsmul w (m + 1) (n + 1)).symm
          _ = ((n + m) + 2) • w := by congr 1; omega
          _ = (n • w + m • w) + 2 • w := by rw [add_nsmul, add_nsmul]
          _ ≤ (b + a) + 2 • w := add_mono (add_mono hn_lo hm_lo) le_rfl
      have hu_def : IsPartialAddDefined (b + a) u := by
        rw [isPartialAddDefined_iff_le_pNegR]
        exact pMul_le_left (pNegR (b + a)) (a + b)
      have hstrict : (b + a) + 2 • w < (b + a) + u :=
        partialAdd_strictMono_left hw2 hu_def
      rw [hbu] at hstrict
      exact (hab_le.trans_lt hstrict).false
    exact le_antisymm (hle_comm x y) (hle_comm y x)

/-- Every simple pseudo MV-algebra has commutative addition `x + y = y + x`. -/
theorem IsSimplePseudoMV.add_comm (hM : IsSimplePseudoMV M) (x y : M) : x + y = y + x :=
  add_comm_of_isArchimedean_and_isChain hM.isArchimedeanPseudoMV hM.isPseudoMVChain x y

/-- Every simple pseudo MV-algebra upgrades canonically to a commutative Chang `MVAlgebra`. -/
@[instance_reducible]
def IsSimplePseudoMV.toMVAlgebra (hM : IsSimplePseudoMV M) : MVAlgebra M :=
  PseudoMVAlgebra.toMVAlgebraOfAddComm M hM.add_comm

end PseudoMVAlgebra

end HolderCommutativity

section HolderRealEmbeddingAndSemisimplicity

namespace UnitIntervalPseudoMV

/-- `Fact (0 ≤ (1 : ℝ))` instance equipping `UnitIntervalPseudoMV ℝ (1 : ℝ)` with its standard
$[0, 1]$ pseudo MV-algebra structure. -/
scoped instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

end UnitIntervalPseudoMV

open scoped UnitIntervalPseudoMV

namespace PseudoMVAlgebra

private theorem isArchimedeanLatticeGroup_of_unitInterval_of_addComm {G : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    (hu : Order.IsStrongOrderUnit u)
    (hArch : IsArchimedeanPseudoMV (UnitIntervalPseudoMV G u)) :
    IsArchimedeanLatticeGroup G := by
  rw [isArchimedeanLatticeGroup_iff]
  intro x y hx0 _ hbound
  obtain ⟨k, hk_pos, hy_le⟩ := (Order.isStrongOrderUnit_iff_exists_pos_nsmul.mp hu).2 y
  let z : UnitIntervalPseudoMV G u := ⟨x ⊓ u, le_inf hx0 hu.nonneg, inf_le_right⟩
  have hz_inf : IsInfinitesimal z := by
    intro n
    rw [UnitIntervalPseudoMV.isPartialNSMulDefined_succ_iff_nsmul_le]
    have hmul_le : (k * (n + 1)) • z.val ≤ k • u :=
      (nsmul_le_nsmul_right (inf_le_left : z.val ≤ x) (k * (n + 1))).trans
        ((hbound (k * (n + 1))).trans hy_le)
    rw [mul_nsmul'] at hmul_le
    have hsub_nonneg : 0 ≤ k • (u - (n + 1) • z.val) := by
      rw [nsmul_sub]
      exact sub_nonneg.mpr hmul_le
    exact sub_nonneg.mp (UnitIntervalPseudoMV.nonneg_of_nsmul_nonneg hk_pos hsub_nonneg)
  have hz0 : x ⊓ u = 0 := congr_arg UnitIntervalPseudoMV.val (hArch hz_inf)
  obtain ⟨m, hm⟩ := hu.2 x
  have hxm : x ≤ m • u := (le_abs_self x).trans hm
  have h0 : (1 • x) ⊓ (m • u) = 0 := nsmul_inf_nsmul_eq_zero hz0 1 m
  rwa [one_nsmul, inf_eq_left.mpr hxm] at h0

/-- Any homomorphism out of a simple pseudo MV-algebra into a nontrivial pseudo MV-algebra is
injective. -/
theorem IsSimplePseudoMV.injective_of_nontrivial {M N : Type*} [PseudoMVAlgebra M]
    [PseudoMVAlgebra N] (hM : IsSimplePseudoMV M) [Nontrivial N] (φ : PseudoMVHom M N) :
    Function.Injective φ := by
  rw [φ.injective_iff_ker_eq_bot]
  refine (hM.eq_bot_or_eq_top φ.ker).resolve_right fun htop ↦ ?_
  have h1 : (1 : M) ∈ φ.ker := htop ▸ PseudoMVIdeal.mem_top 1
  rw [PseudoMVHom.mem_ker, map_one] at h1
  exact nontrivial_iff_one_ne_zero.mp ‹Nontrivial N› h1

/-- **Hölder's Real Embedding Theorem**: every simple pseudo MV-algebra `M` admits a unique
homomorphism into $\Gamma(\mathbb{R}, 1) = [0, 1]$, and that homomorphism is injective. -/
theorem IsSimplePseudoMV.existsUnique_realUnitIntervalHom
    {M : Type*} [PseudoMVAlgebra M] (hM : IsSimplePseudoMV M) :
    ∃! φ : PseudoMVHom M (UnitIntervalPseudoMV ℝ (1 : ℝ)), Function.Injective φ := by
  let G := UniversalGroup M
  let u := universalUnit M
  have hu : Order.IsStrongOrderUnit u := isStrongOrderUnit_universalUnit M
  let ev := universalUnitIntervalEquiv M
  have hcomm_γ : ∀ a b : UnitIntervalPseudoMV G u, a + b = b + a := fun a b ↦
    EquivLike.injective ev.symm (by rw [map_add, map_add, hM.add_comm])
  have hcomm_G : ∀ x y : G, x + y = y + x := (UnitIntervalPseudoMV.add_comm_iff hu).mpr hcomm_γ
  let commGrp : AddCommGroup G := { toAddGroup := inferInstance, add_comm := hcomm_G }
  let ordMon : @IsOrderedAddMonoid G commGrp.toAddCommMonoid inferInstance :=
    @IsOrderedAddMonoid.mk G commGrp.toAddCommMonoid inferInstance
      (fun _ _ hab c ↦ add_le_add_left hab c)
      (fun _ _ hab c ↦ add_le_add_right hab c)
  have hChain_γ : IsPseudoMVChain (UnitIntervalPseudoMV G u) :=
    (ev.isPseudoMVChain_iff).mp hM.isPseudoMVChain
  have hnt_tot : Nontrivial G ∧ Std.Total (α := G) (· ≤ ·) :=
    (UnitIntervalPseudoMV.nontrivial_and_total_iff_isPseudoMVChain hu).mpr hChain_γ
  have _ : Nontrivial G := hnt_tot.1
  have htot : Std.Total (α := G) (· ≤ ·) := hnt_tot.2
  have hArch_γ : IsArchimedeanPseudoMV (UnitIntervalPseudoMV G u) :=
    (ev.isArchimedeanPseudoMV_iff).mp hM.isArchimedeanPseudoMV
  have hArch_G : IsArchimedeanLatticeGroup G :=
    @isArchimedeanLatticeGroup_of_unitInterval_of_addComm G commGrp inferInstance ordMon u
      inferInstance hu hArch_γ
  have hu_pos : (0 : G) < u := hu.pos
  obtain ⟨f, ⟨hf_inj, hf_u⟩, hf_uniq⟩ :=
    @IsArchimedeanLatticeGroup.existsUnique_latticeAddMonoidHom_real_of_pos G commGrp
      inferInstance ordMon htot hArch_G u hu_pos
  let fU : UnitalLatticeAddMonoidHom G ℝ u (1 : ℝ) := ⟨f, hf_u⟩
  let φ : PseudoMVHom M (UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
    (UnitIntervalPseudoMV.mapHom fU).comp ev.toPseudoMVHom
  have hφ_inj : Function.Injective φ :=
    ((UnitIntervalPseudoMV.mapHom_injective_iff hu fU).mpr hf_inj).comp (EquivLike.injective ev)
  refine ⟨φ, hφ_inj, fun ψ hψ_inj ↦ ?_⟩
  let gU := UniversalGroup.liftUnitalHom ψ
  have hgU_inj : Function.Injective gU :=
    (UniversalGroup.liftUnitalHom_injective_iff ψ).mpr hψ_inj
  have hg_eq : gU.toLatticeAddMonoidHom = f :=
    hf_uniq gU.toLatticeAddMonoidHom ⟨hgU_inj, gU.map_unit⟩
  refine PseudoMVHom.ext fun x ↦ UnitIntervalPseudoMV.ext ?_
  calc (ψ x).val = gU (ev x).val :=
        (UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv ψ x).symm
    _ = f (ev x).val := DFunLike.congr_fun hg_eq (ev x).val
    _ = (φ x).val := rfl

/-- Canonical injective Hölder homomorphism `M → UnitIntervalPseudoMV ℝ 1` of a simple pseudo
MV-algebra `M`. -/
noncomputable def IsSimplePseudoMV.realUnitIntervalHom {M : Type*} [PseudoMVAlgebra M]
    (hM : IsSimplePseudoMV M) :
    PseudoMVHom M (UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
  hM.existsUnique_realUnitIntervalHom.choose

/-- `hM.realUnitIntervalHom` is injective. -/
theorem IsSimplePseudoMV.realUnitIntervalHom_injective {M : Type*} [PseudoMVAlgebra M]
    (hM : IsSimplePseudoMV M) :
    Function.Injective hM.realUnitIntervalHom :=
  hM.existsUnique_realUnitIntervalHom.choose_spec.1

/-- Uniqueness of `hM.realUnitIntervalHom`: any homomorphism `M → UnitIntervalPseudoMV ℝ 1`
equals `hM.realUnitIntervalHom`. -/
theorem IsSimplePseudoMV.eq_realUnitIntervalHom {M : Type*} [PseudoMVAlgebra M]
    (hM : IsSimplePseudoMV M) (ψ : PseudoMVHom M (UnitIntervalPseudoMV ℝ (1 : ℝ))) :
    ψ = hM.realUnitIntervalHom := by
  have _ : Nontrivial (UnitIntervalPseudoMV ℝ (1 : ℝ)) := by
    refine ⟨⟨0, 1, fun h ↦ zero_ne_one (congr_arg UnitIntervalPseudoMV.val h)⟩⟩
  exact hM.existsUnique_realUnitIntervalHom.choose_spec.2 ψ (hM.injective_of_nontrivial ψ)

end PseudoMVAlgebra

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- For every normal maximal ideal `I` of `M`, the quotient `I.Quotient` admits a unique injective
homomorphism into $\Gamma(\mathbb{R}, 1) = [0, 1]$. -/
theorem existsUnique_quotient_realUnitIntervalHom (I : PseudoMVIdeal M) [I.IsNormalClass]
    (hmax : I.IsMaximal) :
    ∃! φ : PseudoMVHom I.Quotient (UnitIntervalPseudoMV ℝ (1 : ℝ)), Function.Injective φ :=
  ((I.isSimplePseudoMV_quotient_iff_isMaximal).mpr hmax).existsUnique_realUnitIntervalHom

/-- Canonical injective Hölder embedding `I.Quotient → UnitIntervalPseudoMV ℝ 1` for a normal
maximal ideal `I`. -/
noncomputable def quotientRealUnitIntervalHom (I : PseudoMVIdeal M) [I.IsNormalClass]
    (hmax : I.IsMaximal) :
    PseudoMVHom I.Quotient (UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
  ((I.isSimplePseudoMV_quotient_iff_isMaximal).mpr hmax).realUnitIntervalHom

/-- `I.quotientRealUnitIntervalHom hmax` is injective. -/
theorem quotientRealUnitIntervalHom_injective (I : PseudoMVIdeal M) [I.IsNormalClass]
    (hmax : I.IsMaximal) :
    Function.Injective (I.quotientRealUnitIntervalHom hmax) :=
  ((I.isSimplePseudoMV_quotient_iff_isMaximal).mpr hmax).realUnitIntervalHom_injective

end PseudoMVIdeal

namespace PseudoMVAlgebra

variable {M : Type*} [PseudoMVAlgebra M]

/-- Instance equipping `{I : PseudoMVIdeal M // I.IsMaximal ∧ I.IsNormal}` with `IsNormalClass`. -/
instance instIsNormalClassMaximalNormalSubtype
    (I : {I : PseudoMVIdeal M // I.IsMaximal ∧ I.IsNormal}) :
    I.val.IsNormalClass := ⟨I.property.2⟩

variable (M) in
/-- Canonical evaluation homomorphism
$M \to \prod_{I \in \mathcal{M}(M) \cap \mathcal{N}(M)} \Gamma(\mathbb{R}, 1)$ obtained by
composing $\pi_I : M \to M / I$ with Hölder's real embedding on each normal maximal ideal `I`. -/
noncomputable def normalMaximalRealEvalHom :
    PseudoMVHom M
      (∀ _ : {I : PseudoMVIdeal M // I.IsMaximal ∧ I.IsNormal}, UnitIntervalPseudoMV ℝ (1 : ℝ)) :=
  PseudoMVHom.pi fun I ↦ (I.val.quotientRealUnitIntervalHom I.property.1).comp I.val.quotientMkHom

/-- Coordinate evaluation of `normalMaximalRealEvalHom M` at a normal maximal ideal `I`. -/
@[simp, grind =]
lemma normalMaximalRealEvalHom_apply (x : M)
    (I : {I : PseudoMVIdeal M // I.IsMaximal ∧ I.IsNormal}) :
    normalMaximalRealEvalHom M x I =
      I.val.quotientRealUnitIntervalHom I.property.1 (I.val.quotientMk x) := rfl

/-- Kernel of `normalMaximalRealEvalHom M` equals the intersection of all normal maximal ideals of
`M`. -/
theorem ker_normalMaximalRealEvalHom :
    (normalMaximalRealEvalHom M).ker =
      sInf {I : PseudoMVIdeal M | I.IsMaximal ∧ I.IsNormal} := by
  ext x
  rw [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_sInf, funext_iff]
  refine ⟨fun h I hI ↦ ?_, fun h J ↦ ?_⟩
  · let _ : I.IsNormalClass := ⟨hI.2⟩
    have h0 : I.quotientRealUnitIntervalHom hI.1 (I.quotientMk x) = 0 := h ⟨I, hI⟩
    have hq0 : I.quotientMk x = 0 :=
      (I.quotientRealUnitIntervalHom_injective hI.1) (h0.trans (map_zero _).symm)
    exact I.quotientMk_eq_zero_iff.mp hq0
  · change J.val.quotientRealUnitIntervalHom J.property.1 (J.val.quotientMk x) = 0
    rw [J.val.quotientMk_eq_zero_iff.mpr (h J.val J.property), map_zero]

/-- **Chang–Belluce–Di Nola Subdirect Semisimplicity Theorem**: whenever the intersection of all
normal maximal ideals of `M` equals `{0}` (`⊥`), the canonical evaluation homomorphism
`normalMaximalRealEvalHom M` into $\prod_{I \in \mathcal{M}(M) \cap \mathcal{N}(M)}
\Gamma(\mathbb{R}, 1)$ is injective. -/
theorem normalMaximalRealEvalHom_injective_of_sInf_eq_bot
    (hbot : sInf {I : PseudoMVIdeal M | I.IsMaximal ∧ I.IsNormal} = ⊥) :
    Function.Injective (normalMaximalRealEvalHom M) := by
  rw [(normalMaximalRealEvalHom M).injective_iff_ker_eq_bot, ker_normalMaximalRealEvalHom, hbot]

/-- In particular, every commutative semisimple pseudo MV-algebra embeds injectively via
`normalMaximalRealEvalHom M` into a direct product of copies of $\Gamma(\mathbb{R}, 1) = [0, 1]$. -/
theorem normalMaximalRealEvalHom_injective_of_add_comm_of_isSemisimple
    (hcomm : ∀ x y : M, x + y = y + x) (hss : IsSemisimplePseudoMV M) :
    Function.Injective (normalMaximalRealEvalHom M) := by
  apply normalMaximalRealEvalHom_injective_of_sInf_eq_bot
  have hset : {I : PseudoMVIdeal M | I.IsMaximal ∧ I.IsNormal} = maximalIdeals M := by
    ext I
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, PseudoMVIdeal.isNormal_of_add_comm hcomm I⟩⟩
  rw [hset, ← radical_def]
  exact hss

end PseudoMVAlgebra

end HolderRealEmbeddingAndSemisimplicity
