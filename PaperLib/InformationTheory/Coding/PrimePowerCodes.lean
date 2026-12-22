module

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Linear Codes over Prime-Power Residue Rings

Theory of linear codes $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ over prime-power residue rings for
prime $p$ and integer $t \ge 1$: canonical socle embedding $\iota_{p,t}$, the code socle $S(C)$
and $\mathbb{F}_p$-linear socle code $C_{\mathrm{soc}}$, rank and cardinality bounds via
Ulm–Kaplansky invariants, minimum-distance preservation, the rank Singleton bound and MDR
characterization, existence of free subcodes of free rank $k_1 = u_p(t - 1, C)$, and concrete
witnesses over $\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

* **Canonical prime-power embedding**: `ZMod.primePowMulHom`, `ZMod.primePowMulHom_def`,
  `ZMod.primePowMulHom_apply`, `ZMod.primePowMulHom_injective`,
  `ZMod.mem_range_primePowMulHom_iff`, `ZMod.primePowMulHom_mul`,
  `InformationTheory.Coding.primePowWordEmbed`,
  `InformationTheory.Coding.primePowWordEmbed_def`,
  `InformationTheory.Coding.primePowWordEmbed_apply_hom`,
  `InformationTheory.Coding.primePowWordEmbed_apply`,
  `InformationTheory.Coding.primePowWordEmbed_injective`,
  `InformationTheory.Coding.support_primePowWordEmbed`,
  `InformationTheory.Coding.hammingNorm_primePowWordEmbed`,
  `InformationTheory.Coding.hammingDist_primePowWordEmbed`,
  `InformationTheory.Coding.primePowWordEmbed_smul`.
* **Linear code socle and socle code**: `TauCeti.LinearCode.socle`,
  `TauCeti.LinearCode.socle_def`, `TauCeti.LinearCode.mem_socle_iff`,
  `TauCeti.LinearCode.socle_le`, `TauCeti.LinearCode.socle_bot`,
  `TauCeti.LinearCode.socle_eq_inf_range_primePowWordEmbed`,
  `TauCeti.LinearCode.socle_toAddSubgroup_eq_torsionBy`,
  `TauCeti.LinearCode.socleAddEquivTorsionBy`, `TauCeti.LinearCode.socleCode`,
  `TauCeti.LinearCode.socleCode_def`, `TauCeti.LinearCode.mem_socleCode_iff`,
  `TauCeti.LinearCode.socleCode_bot`, `TauCeti.LinearCode.socleCode_top`,
  `TauCeti.LinearCode.socleCodeAddEquiv`, `TauCeti.LinearCode.socleCodeAddEquiv_apply_coe`,
  `TauCeti.LinearCode.primePowWordEmbed_socleCodeAddEquiv_symm`.
* **Rank, free rank, cardinality bounds, and minimum distance**:
  `TauCeti.LinearCode.pRank_eq_finrank_socleCode`, `TauCeti.LinearCode.pRank_le_card`,
  `TauCeti.LinearCode.pRank_eq_zero_iff`, `TauCeti.LinearCode.socleCode_eq_top_iff`,
  `TauCeti.LinearCode.sum_ulmInvariant_eq_pRank`,
  `TauCeti.LinearCode.sum_succ_mul_ulmInvariant_eq_factorization`,
  `TauCeti.LinearCode.pow_pRank_le_natCard`, `TauCeti.LinearCode.natCard_le_pow_mul_pRank`,
  `TauCeti.LinearCode.pRank_le_padicValNat_natCard`,
  `TauCeti.LinearCode.padicValNat_natCard_le_mul_pRank`,
  `TauCeti.LinearCode.natCard_nsmul_primePow_sub_one`, `TauCeti.LinearCode.ulmInvariant_le_pRank`,
  `TauCeti.LinearCode.hammingMinDist_socle`, `TauCeti.LinearCode.hammingMinDist_socleCode`.
* **Rank Singleton bound and MDR characterization**:
  `TauCeti.LinearCode.pRank_add_hammingMinDist_le_card_add_one`, `TauCeti.LinearCode.IsMDR`,
  `TauCeti.LinearCode.isMDR_def`, `TauCeti.LinearCode.isMDR_iff_of_ne_bot`,
  `TauCeti.LinearCode.not_isMDR_bot`, `TauCeti.LinearCode.IsMDR.ne_bot`,
  `TauCeti.LinearCode.IsMDR.pRank_add_hammingMinDist`,
  `TauCeti.LinearCode.isMDR_iff_of_isMonomialEquivalent`, `TauCeti.LinearCode.isMDR_reindex_iff`,
  `TauCeti.LinearCode.isMDR_iff_isMDS_socleCode`,
  `TauCeti.LinearCode.natCard_eq_pow_mul_pRank_iff_ulmInvariant_eq`,
  `TauCeti.LinearCode.isMDR_iff_natCard_eq_of_isFree`.
* **Free subcodes and $\mathbb{Z}/4\mathbb{Z}$ witnesses**:
  `TauCeti.LinearCode.exists_injective_linearMap_of_freeRank`,
  `TauCeti.LinearCode.exists_free_subcode_of_freeRank`,
  `InformationTheory.Coding.witness_zmodFourNonFreeCode`,
  `InformationTheory.Coding.witness_zmodFourRepetitionCode`,
  `InformationTheory.Coding.witness_zmodFourNonMDRCode`.

## References

* Tim L. Alderson, *Bounds on MLDR Codes Over ${\mathbb Z}_{p^t}$*, arXiv:2408.11107 (2024)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Canonical prime-power embedding -/

namespace ZMod

/-- Canonical additive homomorphism $\mathbb{Z}/p\mathbb{Z} \to_+ \mathbb{Z}/p^t\mathbb{Z}$ given
by multiplication by $p^{t-1}$ (for $t \ge 1$). -/
def primePowMulHom (p t : ℕ) (ht : 1 ≤ t) : ZMod p →+ ZMod (p ^ t) :=
  mulCastHom (p ^ (t - 1)) (by rw [← pow_succ', Nat.sub_add_cancel ht])

/-- Definitional unfolding of `ZMod.primePowMulHom`. -/
theorem primePowMulHom_def (p t : ℕ) (ht : 1 ≤ t) :
    primePowMulHom p t ht =
      mulCastHom (p ^ (t - 1)) (by rw [← pow_succ', Nat.sub_add_cancel ht]) := (rfl)

/-- Evaluation of `ZMod.primePowMulHom` on a residue class. -/
@[simp]
theorem primePowMulHom_apply (p t : ℕ) (ht : 1 ≤ t) (a : ZMod p) :
    primePowMulHom p t ht a = (a.cast : ZMod (p ^ t)) * (p : ZMod (p ^ t)) ^ (t - 1) := by
  rw [primePowMulHom_def, mulCastHom_apply, Nat.cast_pow]

/-- When `p ≠ 0` and `1 ≤ t`, `ZMod.primePowMulHom p t ht` is injective. -/
theorem primePowMulHom_injective {p t : ℕ} (ht : 1 ≤ t) (hp : p ≠ 0) :
    Function.Injective (primePowMulHom p t ht) :=
  mulCastHom_injective (p ^ (t - 1)) (by rw [← pow_succ', Nat.sub_add_cancel ht])
    (pow_ne_zero (t - 1) hp)

/-- When `p ≠ 0` and `1 ≤ t`, the range of `ZMod.primePowMulHom p t ht` is the $p$-torsion
subgroup $\{y \in \mathbb{Z}/p^t\mathbb{Z} \mid p y = 0\}$. -/
theorem mem_range_primePowMulHom_iff {p t : ℕ} (ht : 1 ≤ t) (hp : p ≠ 0) {y : ZMod (p ^ t)} :
    y ∈ Set.range (primePowMulHom p t ht) ↔ (p : ZMod (p ^ t)) * y = 0 := by
  have hmul : p * p ^ (t - 1) = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  rw [primePowMulHom_def, ← (exact_mulCastHom_castHom (p ^ (t - 1)) hmul y),
    ← natCast_mul_eq_zero_iff (p ^ (t - 1)) hmul hp y]

/-- Compatibility of `ZMod.primePowMulHom` with left multiplication in `ZMod p`. -/
theorem primePowMulHom_mul (p t : ℕ) (ht : 1 ≤ t) (c a : ZMod p) :
    primePowMulHom p t ht (c * a) = (c.cast : ZMod (p ^ t)) * primePowMulHom p t ht a := by
  obtain ⟨z, rfl⟩ := intCast_surjective a
  conv_lhs => rw [← intCast_zmod_cast c]
  have hmul : p * p ^ (t - 1) = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  rw [← Int.cast_mul, primePowMulHom_def, mulCastHom_intCast, Int.cast_mul, intCast_cast,
    mul_assoc, ← mulCastHom_intCast (p ^ (t - 1)) hmul z]

end ZMod

namespace InformationTheory.Coding

open TauCeti

/-- Coordinatewise canonical additive embedding
$\iota_{p,t} : (\mathbb{Z}/p\mathbb{Z})^\iota \to_+ (\mathbb{Z}/p^t\mathbb{Z})^\iota$
induced by multiplication by $p^{t-1}$ (for $t \ge 1$). -/
def primePowWordEmbed (p t : ℕ) (ht : 1 ≤ t) (ι : Type*) :
    (ι → ZMod p) →+ (ι → ZMod (p ^ t)) where
  toFun u i := ZMod.primePowMulHom p t ht (u i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

/-- Definitional unfolding of `InformationTheory.Coding.primePowWordEmbed`. -/
theorem primePowWordEmbed_def (p t : ℕ) (ht : 1 ≤ t) (ι : Type*) (u : ι → ZMod p) :
    primePowWordEmbed p t ht ι u = fun i ↦ ZMod.primePowMulHom p t ht (u i) := (rfl)

/-- Coordinatewise evaluation of `InformationTheory.Coding.primePowWordEmbed` in terms of
`ZMod.primePowMulHom`. -/
theorem primePowWordEmbed_apply_hom (p t : ℕ) (ht : 1 ≤ t) (ι : Type*) (u : ι → ZMod p) (i : ι) :
    primePowWordEmbed p t ht ι u i = ZMod.primePowMulHom p t ht (u i) := (rfl)

/-- Coordinatewise evaluation of `InformationTheory.Coding.primePowWordEmbed`. -/
@[simp]
theorem primePowWordEmbed_apply (p t : ℕ) (ht : 1 ≤ t) (ι : Type*) (u : ι → ZMod p) (i : ι) :
    primePowWordEmbed p t ht ι u i =
      ((u i).cast : ZMod (p ^ t)) * (p : ZMod (p ^ t)) ^ (t - 1) := by
  rw [primePowWordEmbed_apply_hom, ZMod.primePowMulHom_apply]

/-- When `p ≠ 0` and `1 ≤ t`, `InformationTheory.Coding.primePowWordEmbed p t ht ι` is
injective. -/
theorem primePowWordEmbed_injective {p t : ℕ} (ht : 1 ≤ t) (hp : p ≠ 0) (ι : Type*) :
    Function.Injective (primePowWordEmbed p t ht ι) :=
  fun _ _ h ↦ funext fun i ↦
    ZMod.primePowMulHom_injective ht hp (congrArg (fun f : ι → ZMod (p ^ t) ↦ f i) h)

/-- When `p ≠ 0` and `1 ≤ t`, `InformationTheory.Coding.primePowWordEmbed` preserves coordinate
supports. -/
theorem support_primePowWordEmbed {p t : ℕ} (ht : 1 ≤ t) (hp : p ≠ 0) {ι : Type*}
    (u : ι → ZMod p) :
    Function.support (primePowWordEmbed p t ht ι u) = Function.support u := by
  ext i
  simp only [Function.mem_support, ne_eq, not_iff_not, primePowWordEmbed_apply_hom]
  exact ⟨fun h ↦ ZMod.primePowMulHom_injective ht hp (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- When `p ≠ 0` and `1 ≤ t`, `InformationTheory.Coding.primePowWordEmbed` preserves Hamming
weight. -/
theorem hammingNorm_primePowWordEmbed {p t : ℕ} (ht : 1 ≤ t) (hp : p ≠ 0) {ι : Type*}
    [Fintype ι] (u : ι → ZMod p) :
    hammingNorm (primePowWordEmbed p t ht ι u) = hammingNorm u :=
  hammingNorm_eq_hammingNorm_of_support_eq (support_primePowWordEmbed ht hp u)

/-- When `p ≠ 0` and `1 ≤ t`, `InformationTheory.Coding.primePowWordEmbed` preserves Hamming
distance. -/
theorem hammingDist_primePowWordEmbed {p t : ℕ} (ht : 1 ≤ t) (hp : p ≠ 0) {ι : Type*}
    [Fintype ι] (u v : ι → ZMod p) :
    hammingDist (primePowWordEmbed p t ht ι u) (primePowWordEmbed p t ht ι v) =
      hammingDist u v := by
  rw [hammingDist_eq_hammingNorm_sub, ← map_sub, hammingNorm_primePowWordEmbed ht hp,
    ← hammingDist_eq_hammingNorm_sub]

/-- Scalar compatibility of `InformationTheory.Coding.primePowWordEmbed` with
`ZMod p`-multiplication. -/
theorem primePowWordEmbed_smul (p t : ℕ) (ht : 1 ≤ t) (ι : Type*) (c : ZMod p)
    (u : ι → ZMod p) :
    primePowWordEmbed p t ht ι (c • u) =
      (c.cast : ZMod (p ^ t)) • primePowWordEmbed p t ht ι u := by
  ext i
  rw [primePowWordEmbed_apply_hom, Pi.smul_apply, smul_eq_mul, ZMod.primePowMulHom_mul,
    Pi.smul_apply, smul_eq_mul, primePowWordEmbed_apply_hom]

end InformationTheory.Coding

/-! ### 2. Linear code socle and socle code -/

namespace TauCeti.LinearCode

open InformationTheory.Coding

section Socle

variable {p t : ℕ} {ι : Type*}

/-- The *socle* $S(C) = \{x \in C \mid p x = 0\}$ of a linear code
$C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$. -/
def socle (C : LinearCode (ZMod (p ^ t)) ι) : LinearCode (ZMod (p ^ t)) ι :=
  C ⊓ Submodule.torsionBy (ZMod (p ^ t)) (ι → ZMod (p ^ t)) (p : ZMod (p ^ t))

/-- Definitional unfolding of `TauCeti.LinearCode.socle`. -/
theorem socle_def (C : LinearCode (ZMod (p ^ t)) ι) :
    C.socle = C ⊓ Submodule.torsionBy (ZMod (p ^ t)) (ι → ZMod (p ^ t)) (p : ZMod (p ^ t)) :=
  (rfl)

/-- Membership in the socle $S(C)$ means lying in $C$ and being annihilated by $p$. -/
@[simp, grind =]
theorem mem_socle_iff {C : LinearCode (ZMod (p ^ t)) ι} {x : ι → ZMod (p ^ t)} :
    x ∈ C.socle ↔ x ∈ C ∧ (p : ZMod (p ^ t)) • x = 0 := by
  rw [socle_def, Submodule.mem_inf, Submodule.mem_torsionBy_iff]

/-- The socle $S(C)$ is a subcode of $C$. -/
theorem socle_le (C : LinearCode (ZMod (p ^ t)) ι) : C.socle ≤ C := inf_le_left

/-- The socle of the zero code is the zero code. -/
@[simp]
theorem socle_bot (p t : ℕ) (ι : Type*) :
    (⊥ : LinearCode (ZMod (p ^ t)) ι).socle = ⊥ :=
  bot_inf_eq _

/-- When `1 ≤ t` and `p ≠ 0`, the additive subgroup of `C.socle` equals the intersection of `C`
with the image of `primePowWordEmbed p t ht ι`. -/
theorem socle_eq_inf_range_primePowWordEmbed (ht : 1 ≤ t) (hp : p ≠ 0)
    (C : LinearCode (ZMod (p ^ t)) ι) :
    C.socle.toAddSubgroup = C.toAddSubgroup ⊓ (primePowWordEmbed p t ht ι).range := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, mem_socle_iff, AddSubgroup.mem_inf,
    AddMonoidHom.mem_range]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hpx
    have hi : ∀ i : ι, x i ∈ Set.range (ZMod.primePowMulHom p t ht) := fun i ↦
      (ZMod.mem_range_primePowMulHom_iff ht hp).mpr (congrFun hpx i)
    choose u hu using hi
    exact ⟨u, funext fun i ↦ by rw [primePowWordEmbed_apply_hom, hu i]⟩
  · rintro ⟨u, rfl⟩
    funext i
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, primePowWordEmbed_apply_hom]
    exact (ZMod.mem_range_primePowMulHom_iff ht hp).mp ⟨u i, rfl⟩

/-- The underlying additive subgroup of `C.socle` is the $p$-torsion subgroup `C[p]` embedded into
the ambient word space. -/
theorem socle_toAddSubgroup_eq_torsionBy (C : LinearCode (ZMod (p ^ t)) ι) :
    C.socle.toAddSubgroup =
      (AddSubgroup.torsionBy C (p : ℤ)).map C.toAddSubgroup.subtype := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, mem_socle_iff, AddSubgroup.mem_map,
    AddSubgroup.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨hx, hpx⟩
    refine ⟨x, hx, AddSubgroup.torsionBy.nsmul_iff.mpr (Subtype.ext ?_), rfl⟩
    simpa [Nat.cast_smul_eq_nsmul] using hpx
  · rintro ⟨y, hy, hpy, rfl⟩
    refine ⟨hy, ?_⟩
    have h1 : p • (⟨y, hy⟩ : C) = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hpy
    have h2 : p • y = 0 := congrArg Subtype.val h1
    simpa [Nat.cast_smul_eq_nsmul] using h2

/-- Canonical additive equivalence `C.socle ≃+ AddSubgroup.torsionBy C (p : ℤ)`. -/
def socleAddEquivTorsionBy (C : LinearCode (ZMod (p ^ t)) ι) :
    C.socle ≃+ AddSubgroup.torsionBy C (p : ℤ) where
  toFun x := ⟨⟨x.val, (mem_socle_iff.mp x.property).1⟩, AddSubgroup.torsionBy.nsmul_iff.mpr <|
    Subtype.ext <| by simpa [Nat.cast_smul_eq_nsmul] using (mem_socle_iff.mp x.property).2⟩
  invFun y := ⟨y.val.val, mem_socle_iff.mpr ⟨y.val.property, by
    have h1 : p • (y.val : ι → ZMod (p ^ t)) = 0 :=
      congrArg (fun z : AddSubgroup.torsionBy C (p : ℤ) ↦ (z.val : ι → ZMod (p ^ t)))
        (AddSubgroup.torsionBy.nsmul y)
    rwa [Nat.cast_smul_eq_nsmul]⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The *socle code* $C_{\mathrm{soc}} = \iota_{p,t}^{-1}(S(C)) \le (\mathbb{Z}/p\mathbb{Z})^\iota$
of a linear code $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ (for $t \ge 1$). -/
def socleCode (ht : 1 ≤ t) (C : LinearCode (ZMod (p ^ t)) ι) : LinearCode (ZMod p) ι :=
  AddSubgroup.toZModSubmodule p (C.toAddSubgroup.comap (primePowWordEmbed p t ht ι))

/-- Definitional unfolding of `TauCeti.LinearCode.socleCode`. -/
theorem socleCode_def (ht : 1 ≤ t) (C : LinearCode (ZMod (p ^ t)) ι) :
    C.socleCode ht =
      AddSubgroup.toZModSubmodule p (C.toAddSubgroup.comap (primePowWordEmbed p t ht ι)) :=
  (rfl)

/-- Membership in the socle code $C_{\mathrm{soc}}$ means lying in the preimage of $C$ under
`primePowWordEmbed p t ht ι`. -/
@[simp, grind =]
theorem mem_socleCode_iff {ht : 1 ≤ t} {C : LinearCode (ZMod (p ^ t)) ι} {u : ι → ZMod p} :
    u ∈ C.socleCode ht ↔ primePowWordEmbed p t ht ι u ∈ C :=
  Iff.rfl

/-- When `1 ≤ t` and `p ≠ 0`, the socle code of the zero code is the zero code. -/
@[simp]
theorem socleCode_bot (ht : 1 ≤ t) (hp : p ≠ 0) (ι : Type*) :
    (⊥ : LinearCode (ZMod (p ^ t)) ι).socleCode ht = ⊥ := by
  ext u
  rw [mem_socleCode_iff, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun h ↦ primePowWordEmbed_injective ht hp ι (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- The socle code of the full ambient space is the full ambient space over
$\mathbb{Z}/p\mathbb{Z}$. -/
@[simp]
theorem socleCode_top (ht : 1 ≤ t) (ι : Type*) :
    (⊤ : LinearCode (ZMod (p ^ t)) ι).socleCode ht = ⊤ := by
  ext u
  simp

private def socleCodeHom (ht : 1 ≤ t) (C : LinearCode (ZMod (p ^ t)) ι) :
    C.socleCode ht →+ C.socle where
  toFun u := ⟨primePowWordEmbed p t ht ι u.val, mem_socle_iff.mpr ⟨u.property, by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, primePowWordEmbed_apply_hom,
      ZMod.primePowMulHom_def]
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (u.val i)
    have hmul : p * p ^ (t - 1) = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
    rw [← hz, ZMod.mulCastHom_intCast]
    calc (p : ZMod (p ^ t)) * ((z : ZMod (p ^ t)) * (p ^ (t - 1) : ℕ))
        = (z : ZMod (p ^ t)) * ((p * p ^ (t - 1) : ℕ) : ZMod (p ^ t)) := by push_cast; ring
      _ = 0 := by rw [hmul, ZMod.natCast_self, mul_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private lemma socleCodeHom_bijective (ht : 1 ≤ t) (hp : p ≠ 0)
    (C : LinearCode (ZMod (p ^ t)) ι) :
    Function.Bijective (socleCodeHom ht C) := by
  refine ⟨fun u v h ↦
    Subtype.ext (primePowWordEmbed_injective ht hp ι (congrArg Subtype.val h)), fun x ↦ ?_⟩
  have hx : x.val ∈ C.toAddSubgroup ⊓ (primePowWordEmbed p t ht ι).range := by
    rw [← socle_eq_inf_range_primePowWordEmbed ht hp]
    exact x.property
  obtain ⟨u, hu⟩ := hx.2
  exact ⟨⟨u, mem_socleCode_iff.mpr (hu ▸ hx.1)⟩, Subtype.ext hu⟩

/-- When `1 ≤ t` and `p ≠ 0`, `InformationTheory.Coding.primePowWordEmbed` restricts to an
additive isomorphism $C_{\mathrm{soc}} \simeq_+ S(C)$. -/
noncomputable def socleCodeAddEquiv (ht : 1 ≤ t) (hp : p ≠ 0)
    (C : LinearCode (ZMod (p ^ t)) ι) :
    C.socleCode ht ≃+ C.socle :=
  AddEquiv.ofBijective (socleCodeHom ht C) (socleCodeHom_bijective ht hp C)

/-- Forward evaluation of `socleCodeAddEquiv` on the underlying codeword. -/
@[simp]
theorem socleCodeAddEquiv_apply_coe (ht : 1 ≤ t) (hp : p ≠ 0)
    (C : LinearCode (ZMod (p ^ t)) ι) (u : C.socleCode ht) :
    (C.socleCodeAddEquiv ht hp u : ι → ZMod (p ^ t)) = primePowWordEmbed p t ht ι u.val :=
  (rfl)

/-- Applying `primePowWordEmbed` to `(C.socleCodeAddEquiv ht hp).symm x` recovers `x`. -/
@[simp]
theorem primePowWordEmbed_socleCodeAddEquiv_symm (ht : 1 ≤ t) (hp : p ≠ 0)
    (C : LinearCode (ZMod (p ^ t)) ι) (x : C.socle) :
    primePowWordEmbed p t ht ι ((C.socleCodeAddEquiv ht hp).symm x).val = x.val :=
  congrArg Subtype.val ((C.socleCodeAddEquiv ht hp).apply_symm_apply x)

end Socle

/-! ### 3. Socle code dimension, rank, free rank, cardinality bounds, and minimum distance -/

section SocleProperties

private lemma pow_nsmul_eq_zero_ambient {p t : ℕ} {ι : Type*} (x : ι → ZMod (p ^ t)) :
    p ^ t • x = 0 := by
  funext i
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma exists_pow_nsmul_ne_zero_and_nsmul_eq_zero {p t : ℕ} {ι : Type*}
    {x : ι → ZMod (p ^ t)} (hx : x ≠ 0) :
    ∃ j < t, p ^ j • x ≠ 0 ∧ p • (p ^ j • x) = 0 := by
  classical
  cases t with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    exact absurd (Subsingleton.elim x 0) hx
  | succ m =>
    let S : Finset ℕ := (Finset.range (m + 1)).filter fun j ↦ p ^ j • x ≠ 0
    have hS : S.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by simpa⟩⟩
    let j := S.max' hS
    have hjS : j ∈ S := Finset.max'_mem S hS
    have hj_lt : j < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hjS).1
    have hj_ne : p ^ j • x ≠ 0 := (Finset.mem_filter.mp hjS).2
    refine ⟨j, hj_lt, hj_ne, ?_⟩
    rw [← mul_nsmul', ← pow_succ']
    by_cases hjt : j + 1 = m + 1
    · rw [hjt]
      exact pow_nsmul_eq_zero_ambient x
    · by_contra hne
      have hmem : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle : j + 1 ≤ j := Finset.le_max' S (j + 1) hmem
      omega

private lemma ulmSubgroup_eq_bot_of_ge {p t : ℕ} {ι : Type*} (C : LinearCode (ZMod (p ^ t)) ι)
    {j : ℕ} (hj : t ≤ j) : AddCommGroup.ulmSubgroup C p j = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  rcases AddCommGroup.mem_ulmSubgroup_iff.mp hx with ⟨⟨y, rfl⟩, -⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, mul_comm, mul_nsmul']
  have hy : p ^ t • y = 0 := Subtype.ext (pow_nsmul_eq_zero_ambient y.val)
  rw [hy, nsmul_zero]

private lemma ulmInvariant_eq_zero_of_ge {p t : ℕ} {ι : Type*} (C : LinearCode (ZMod (p ^ t)) ι)
    {j : ℕ} (hj : t ≤ j) : AddCommGroup.ulmInvariant C p j = 0 := by
  have hbot := ulmSubgroup_eq_bot_of_ge C hj
  have hcard : Nat.card (AddCommGroup.UlmQuotient C p j) = 1 := by
    have : Subsingleton (AddCommGroup.ulmSubgroup C p j) := by rw [hbot]; infer_instance
    have : Subsingleton (AddCommGroup.UlmQuotient C p j) :=
      Function.Surjective.subsingleton (AddCommGroup.ulmQuotientMk_surjective C p j)
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [AddCommGroup.ulmInvariant_def, hcard, Nat.factorization_one, zero_apply]

private lemma card_ulmSubgroup_eq_card_ulmQuotient_mul {G : Type*} [AddCommGroup G] (p k : ℕ) :
    Nat.card (AddCommGroup.ulmSubgroup G p k) =
      Nat.card (AddCommGroup.UlmQuotient G p k) *
        Nat.card (AddCommGroup.ulmSubgroup G p (k + 1)) := by
  let f := AddCommGroup.ulmQuotientMk G p k
  have heq : f.ker ≃+ AddCommGroup.ulmSubgroup G p (k + 1) :=
    { toFun := fun x ↦ ⟨x.val.val, (AddCommGroup.ulmQuotientMk_eq_zero_iff x.val).mp x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, AddCommGroup.ulmSubgroup_succ_le p k y.property⟩,
        (AddCommGroup.ulmQuotientMk_eq_zero_iff _).mpr y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hmul := AddSubgroup.card_ker_mul_card_of_surjective
    (AddCommGroup.ulmQuotientMk_surjective G p k)
  rw [Nat.card_congr heq.toEquiv, mul_comm] at hmul
  exact hmul.symm

section PrimeFinite

variable {p t : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]

/-- For prime $p$, $t \ge 1$, and finite $\iota$, the $p$-rank of
$C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ equals the $\mathbb{F}_p$-dimension of its socle code
$C_{\mathrm{soc}}$. -/
theorem pRank_eq_finrank_socleCode (ht : 1 ≤ t) (C : LinearCode (ZMod (p ^ t)) ι) :
    AddCommGroup.pRank C p = Module.finrank (ZMod p) (C.socleCode ht) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hcard : Nat.card (C.socleCode ht) = p ^ AddCommGroup.pRank C p := by
    rw [Nat.card_congr (C.socleCodeAddEquiv ht hp.ne_zero).toEquiv,
      Nat.card_congr C.socleAddEquivTorsionBy.toEquiv,
      AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp]
  classical
  let _ : Fintype (C.socleCode ht) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p] at hcard
  exact (Nat.pow_right_injective hp.two_le hcard).symm

/-- A linear code $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ is zero if and only if its $p$-rank is
zero. -/
theorem pRank_eq_zero_iff (C : LinearCode (ZMod (p ^ t)) ι) :
    C = ⊥ ↔ AddCommGroup.pRank C p = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  constructor
  · rintro rfl
    have hsub : AddSubgroup.torsionBy (⊥ : LinearCode (ZMod (p ^ t)) ι) (p : ℤ) = ⊥ :=
      Subsingleton.elim _ _
    rw [AddCommGroup.pRank_def, hsub, AddSubgroup.card_bot, Nat.factorization_one,
      zero_apply]
  · intro hr
    by_contra hne
    obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨j, -, hj_ne, hj_kill⟩ := exists_pow_nsmul_ne_zero_and_nsmul_eq_zero hx0
    let y : C := ⟨p ^ j • x, C.toAddSubgroup.nsmul_mem hxC (p ^ j)⟩
    have hy0 : y ≠ 0 := fun h ↦ hj_ne (congrArg Subtype.val h)
    have hy_tor : y ∈ AddSubgroup.torsionBy C (p : ℤ) :=
      AddSubgroup.torsionBy.nsmul_iff.mpr (Subtype.ext hj_kill)
    have hnt : Nontrivial (AddSubgroup.torsionBy C (p : ℤ)) :=
      ⟨⟨⟨y, hy_tor⟩, 0, fun h ↦ hy0 (congrArg Subtype.val h)⟩⟩
    have hcard_gt : 1 < Nat.card (AddSubgroup.torsionBy C (p : ℤ)) := Finite.one_lt_card
    rw [AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp, hr, pow_zero] at hcard_gt
    exact (lt_irrefl 1) hcard_gt

/-- Ulm rank summation over `Finset.range t` for linear codes over `ZMod (p ^ t)`. -/
theorem sum_ulmInvariant_eq_pRank (C : LinearCode (ZMod (p ^ t)) ι) :
    ∑ j ∈ Finset.range t, AddCommGroup.ulmInvariant C p j = AddCommGroup.pRank C p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hsum := AddCommGroup.sum_ulmInvariant_eq_pRank (G := C) hp
    (le_max_right t ((Nat.card C).factorization p))
  rw [← hsum]
  refine Finset.sum_subset (Finset.range_mono (le_max_left t _)) fun j _ hj2 ↦ ?_
  exact ulmInvariant_eq_zero_of_ge C (Nat.le_of_not_lt (Finset.mem_range.not.mp hj2))

/-- Ulm valuation summation over `Finset.range t` for linear codes over `ZMod (p ^ t)`. -/
theorem sum_succ_mul_ulmInvariant_eq_factorization (C : LinearCode (ZMod (p ^ t)) ι) :
    ∑ j ∈ Finset.range t, (j + 1) * AddCommGroup.ulmInvariant C p j =
      (Nat.card C).factorization p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hsum := AddCommGroup.sum_succ_mul_ulmInvariant_eq_factorization (G := C) hp
    (le_max_right t ((Nat.card C).factorization p))
  rw [← hsum]
  refine Finset.sum_subset (Finset.range_mono (le_max_left t _)) fun j _ hj2 ↦ ?_
  rw [ulmInvariant_eq_zero_of_ge C (Nat.le_of_not_lt (Finset.mem_range.not.mp hj2)), mul_zero]

private lemma natCard_eq_pow_factorization (C : LinearCode (ZMod (p ^ t)) ι) :
    Nat.card C = p ^ (Nat.card C).factorization p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  classical
  let _ := Fintype.ofFinite ι
  have hdvd : Nat.card C ∣ p ^ (t * Fintype.card ι) := by
    have h1 : Nat.card C ∣ Nat.card (ι → ZMod (p ^ t)) :=
      ⟨C.toAddSubgroup.index, (AddSubgroup.card_mul_index C.toAddSubgroup).symm⟩
    rwa [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := ι), ← pow_mul] at h1
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rw [hm, hp.factorization_pow, Finsupp.single_eq_same]

/-- Lower bound $p^{r_p(C)} \le |C|$ for any linear code over $\mathbb{Z}/p^t\mathbb{Z}$. -/
theorem pow_pRank_le_natCard (C : LinearCode (ZMod (p ^ t)) ι) :
    p ^ AddCommGroup.pRank C p ≤ Nat.card C := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  rw [← AddCommGroup.card_torsionBy_prime_eq_pow_pRank (G := C) hp]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- Upper bound $|C| \le p^{t \cdot r_p(C)}$ for any linear code over $\mathbb{Z}/p^t\mathbb{Z}$. -/
theorem natCard_le_pow_mul_pRank (C : LinearCode (ZMod (p ^ t)) ι) :
    Nat.card C ≤ p ^ (t * AddCommGroup.pRank C p) := by
  have hp : p.Prime := Fact.out
  rw [natCard_eq_pow_factorization C, ← sum_succ_mul_ulmInvariant_eq_factorization C,
    ← sum_ulmInvariant_eq_pRank C, Finset.mul_sum]
  refine Nat.pow_le_pow_right hp.pos (Finset.sum_le_sum fun j hj ↦ ?_)
  exact Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)

/-- Valuation lower bound $r_p(C) \le v_p(|C|)$ for any linear code over
$\mathbb{Z}/p^t\mathbb{Z}$. -/
theorem pRank_le_padicValNat_natCard (C : LinearCode (ZMod (p ^ t)) ι) :
    AddCommGroup.pRank C p ≤ padicValNat p (Nat.card C) := by
  have hp : p.Prime := Fact.out
  have hle := pow_pRank_le_natCard C
  rw [natCard_eq_pow_factorization C] at hle
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle

/-- Valuation upper bound $v_p(|C|) \le t \cdot r_p(C)$ for any linear code over
$\mathbb{Z}/p^t\mathbb{Z}$. -/
theorem padicValNat_natCard_le_mul_pRank (C : LinearCode (ZMod (p ^ t)) ι) :
    padicValNat p (Nat.card C) ≤ t * AddCommGroup.pRank C p := by
  have hp : p.Prime := Fact.out
  have hle := natCard_le_pow_mul_pRank C
  rw [natCard_eq_pow_factorization C] at hle
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle

/-- Exact cardinality of the top multiple subgroup: $|p^{t-1} C| = p^{u_p(t-1, C)}$. -/
theorem natCard_nsmul_primePow_sub_one (C : LinearCode (ZMod (p ^ t)) ι) :
    Nat.card (AddCommGroup.nsmulSubgroup C (p ^ (t - 1))) =
      p ^ AddCommGroup.ulmInvariant C p (t - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  cases t with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have : Subsingleton C := inferInstance
    have : Unique (AddCommGroup.nsmulSubgroup C (p ^ 0)) := uniqueOfSubsingleton 0
    rw [Nat.zero_sub, Nat.card_unique, ulmInvariant_eq_zero_of_ge C (le_refl 0), pow_zero]
  | succ m =>
    have hm : ∀ x : C, p • (p ^ m • x) = 0 := fun x ↦
      Subtype.ext (by rw [← mul_nsmul', ← pow_succ']; exact pow_nsmul_eq_zero_ambient x.val)
    have hnsmul_eq : AddCommGroup.nsmulSubgroup C (p ^ m) =
        AddCommGroup.ulmSubgroup C p m := by
      rw [AddCommGroup.ulmSubgroup_def]
      refine le_antisymm (le_inf le_rfl fun x hx ↦ ?_) inf_le_left
      rcases AddCommGroup.mem_nsmulSubgroup_iff.mp hx with ⟨y, rfl⟩
      exact AddSubgroup.torsionBy.nsmul_iff.mpr (hm y)
    have hrel := card_ulmSubgroup_eq_card_ulmQuotient_mul (G := C) p m
    rw [AddCommGroup.card_ulmQuotient_eq_pow_ulmInvariant hp m,
      ulmSubgroup_eq_bot_of_ge C (le_refl (m + 1)), AddSubgroup.card_bot, mul_one] at hrel
    simpa [Nat.succ_sub_one, hnsmul_eq] using hrel

/-- Free rank is bounded above by rank: $u_p(t-1, C) \le r_p(C)$. -/
theorem ulmInvariant_le_pRank (C : LinearCode (ZMod (p ^ t)) ι) :
    AddCommGroup.ulmInvariant C p (t - 1) ≤ AddCommGroup.pRank C p := by
  cases t with
  | zero =>
    rw [ulmInvariant_eq_zero_of_ge C (le_refl 0)]
    exact Nat.zero_le _
  | succ m =>
    rw [← sum_ulmInvariant_eq_pRank C, Nat.succ_sub_one]
    exact Finset.single_le_sum (f := fun j ↦ AddCommGroup.ulmInvariant C p j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self m))

end PrimeFinite

section FintypeRank

variable {p t : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Rank bound $r_p(C) \le |\iota|$ for any linear code over $\mathbb{Z}/p^t\mathbb{Z}$. -/
theorem pRank_le_card (C : LinearCode (ZMod (p ^ t)) ι) :
    AddCommGroup.pRank C p ≤ Fintype.card ι := by
  cases t with
  | zero =>
    have hbot : C = ⊥ := by
      have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
      rw [Submodule.eq_bot_iff]
      exact fun x _ ↦ Subsingleton.elim x 0
    rw [(pRank_eq_zero_iff C).mp hbot]
    exact Nat.zero_le _
  | succ m =>
    rw [pRank_eq_finrank_socleCode (Nat.succ_pos m) C]
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (C.socleCode _)

/-- For $t \ge 1$, the socle code $C_{\mathrm{soc}}$ is the whole ambient space
$(\mathbb{Z}/p\mathbb{Z})^\iota$ if and only if $r_p(C) = |\iota|$. -/
theorem socleCode_eq_top_iff {ht : 1 ≤ t} (C : LinearCode (ZMod (p ^ t)) ι) :
    C.socleCode ht = ⊤ ↔ AddCommGroup.pRank C p = Fintype.card ι := by
  rw [pRank_eq_finrank_socleCode ht C]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fintype_fun_eq_card]

end FintypeRank

section MinDistance

/-- The minimum Hamming distance of a linear code $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ coincides
with that of its socle $S(C)$. -/
theorem hammingMinDist_socle {p t : ℕ} {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod (p ^ t)) ι) :
    (C.socle : Set (ι → ZMod (p ^ t))).hammingMinDist =
      (C : Set (ι → ZMod (p ^ t))).hammingMinDist := by
  by_cases hC : C = ⊥
  · rw [hC, socle_bot]
  · have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
    obtain ⟨x, hxC, hx0, hxd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_add
    obtain ⟨j, -, hj_ne, hj_kill⟩ := exists_pow_nsmul_ne_zero_and_nsmul_eq_zero hx0
    let y : ι → ZMod (p ^ t) := p ^ j • x
    have hy_mem : y ∈ C.socle := mem_socle_iff.mpr
      ⟨C.toAddSubgroup.nsmul_mem hxC (p ^ j), by rw [Nat.cast_smul_eq_nsmul]; exact hj_kill⟩
    have hsupp : Function.support y ⊆ Function.support x := fun i hi ↦ by
      rw [Function.mem_support] at hi ⊢
      intro hxi
      exact hi (by simp [y, hxi])
    have hwt : hammingNorm y ≤ hammingNorm x :=
      hammingNorm_le_hammingNorm_of_support_subset hsupp
    have hs_nt : (C.socle : Set (ι → ZMod (p ^ t))).Nontrivial :=
      ⟨0, C.socle.zero_mem, y, hy_mem, hj_ne.symm⟩
    refine le_antisymm ?_ (Set.hammingMinDist_le_of_subset hs_nt C.socle_le)
    calc (C.socle : Set (ι → ZMod (p ^ t))).hammingMinDist
        ≤ hammingNorm y := Set.hammingMinDist_le_hammingNorm C.socle.zero_mem hy_mem hj_ne
      _ ≤ hammingNorm x := hwt
      _ = (C : Set (ι → ZMod (p ^ t))).hammingMinDist := hxd

/-- When `1 ≤ t` and `p ≠ 0`, the minimum Hamming distance of the socle code $C_{\mathrm{soc}}$
coincides with that of $C$. -/
theorem hammingMinDist_socleCode {p t : ℕ} (ht : 1 ≤ t) (hp : p ≠ 0) {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod (p ^ t)) ι) :
    (C.socleCode ht : Set (ι → ZMod p)).hammingMinDist =
      (C : Set (ι → ZMod (p ^ t))).hammingMinDist := by
  rw [← hammingMinDist_socle C]
  have him : primePowWordEmbed p t ht ι '' (C.socleCode ht : Set (ι → ZMod p)) =
      (C.socle : Set (ι → ZMod (p ^ t))) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, mem_socleCode_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (C.socleCodeAddEquiv ht hp ⟨u, hu⟩).property
    · intro hx
      exact ⟨((C.socleCodeAddEquiv ht hp).symm ⟨x, hx⟩).val,
        ((C.socleCodeAddEquiv ht hp).symm ⟨x, hx⟩).property,
        primePowWordEmbed_socleCodeAddEquiv_symm ht hp C ⟨x, hx⟩⟩
  rw [← him]
  exact (Set.hammingMinDist_image (primePowWordEmbed p t ht ι)
    fun u _ v _ _ ↦ hammingDist_primePowWordEmbed ht hp u v).symm

end MinDistance

end SocleProperties

/-! ### 4. Rank Singleton bound and MDR characterization -/

section SingletonMDR

/-- **Rank Singleton bound**: for prime $p$, $t \ge 1$, and any nonzero linear code
$C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$, $r_p(C) + d_H(C) \le |\iota| + 1$. -/
theorem pRank_add_hammingMinDist_le_card_add_one {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod (p ^ t)) ι} (hC : C ≠ ⊥) :
    AddCommGroup.pRank C p + (C : Set (ι → ZMod (p ^ t))).hammingMinDist ≤ Fintype.card ι + 1 := by
  have hp : p.Prime := Fact.out
  have hsoc_ne : C.socleCode ht ≠ ⊥ := by
    intro h
    have hpr : AddCommGroup.pRank C p = 0 := by
      rw [pRank_eq_finrank_socleCode ht C, h, finrank_bot]
    exact hC ((pRank_eq_zero_iff C).mpr hpr)
  rw [pRank_eq_finrank_socleCode ht C, ← hammingMinDist_socleCode ht hp.ne_zero C]
  exact finrank_add_hammingMinDist_le_card_add_one hsoc_ne

/-- A linear code $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ is **maximum distance with respect to
rank** (`IsMDR`) if $C \neq \bot$ and $r_p(C) + d_H(C) = |\iota| + 1$. -/
def IsMDR {p t : ℕ} {ι : Type*} [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι) : Prop :=
  C ≠ ⊥ ∧ AddCommGroup.pRank C p + (C : Set (ι → ZMod (p ^ t))).hammingMinDist = Fintype.card ι + 1

/-- Definitional characterization of `IsMDR`. -/
theorem isMDR_def {p t : ℕ} {ι : Type*} [Fintype ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    IsMDR C ↔
      C ≠ ⊥ ∧
        AddCommGroup.pRank C p + (C : Set (ι → ZMod (p ^ t))).hammingMinDist =
          Fintype.card ι + 1 :=
  Iff.rfl

/-- For a nonzero linear code `C`, `IsMDR C` reduces to the rank Singleton equality. -/
@[simp, grind =]
theorem isMDR_iff_of_ne_bot {p t : ℕ} {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod (p ^ t)) ι} (hC : C ≠ ⊥) :
    IsMDR C ↔
      AddCommGroup.pRank C p + (C : Set (ι → ZMod (p ^ t))).hammingMinDist = Fintype.card ι + 1 :=
  and_iff_right hC

/-- The zero code is never MDR. -/
@[simp]
theorem not_isMDR_bot {p t : ℕ} {ι : Type*} [Fintype ι] :
    ¬ IsMDR (⊥ : LinearCode (ZMod (p ^ t)) ι) :=
  fun h ↦ h.1 rfl

/-- Every MDR code is nonzero. -/
theorem IsMDR.ne_bot {p t : ℕ} {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod (p ^ t)) ι} (h : IsMDR C) : C ≠ ⊥ :=
  h.1

/-- Every MDR code attains equality in the rank Singleton bound. -/
theorem IsMDR.pRank_add_hammingMinDist {p t : ℕ} {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod (p ^ t)) ι} (h : IsMDR C) :
    AddCommGroup.pRank C p + (C : Set (ι → ZMod (p ^ t))).hammingMinDist = Fintype.card ι + 1 :=
  h.2

/-- Monomial equivalence preserves `IsMDR`. -/
theorem isMDR_iff_of_isMonomialEquivalent {p t : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : LinearCode (ZMod (p ^ t)) ι} {D : LinearCode (ZMod (p ^ t)) κ}
    (h : IsMonomialEquivalent C D) :
    IsMDR C ↔ IsMDR D := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  let φ := monomialEquiv u e
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  have hbot : C ≠ ⊥ ↔ C.map (φ : (ι → ZMod (p ^ t)) →ₗ[ZMod (p ^ t)] (κ → ZMod (p ^ t))) ≠ ⊥ := by
    simp [Submodule.map_eq_bot_iff]
  have hrk : AddCommGroup.pRank C p =
      AddCommGroup.pRank (C.map (φ : (ι → ZMod (p ^ t)) →ₗ[ZMod (p ^ t)] (κ → ZMod (p ^ t)))) p :=
    AddCommGroup.pRank_congr (monomialCodeEquiv u e rfl).toAddEquiv p
  rw [isMDR_def, isMDR_def, hbot, hrk, h.hammingMinDist_eq, hcard]

/-- Reindexing coordinates preserves `IsMDR`. -/
@[simp]
theorem isMDR_reindex_iff {p t : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : LinearCode (ZMod (p ^ t)) ι) (e : κ ≃ ι) :
    IsMDR (C.map (LinearEquiv.funCongrLeft (ZMod (p ^ t)) (ZMod (p ^ t)) e).toLinearMap) ↔
      IsMDR C := by
  have hp : IsPermutationEquivalent C
      (C.map (LinearEquiv.funCongrLeft (ZMod (p ^ t)) (ZMod (p ^ t)) e).toLinearMap) :=
    isPermutationEquivalent_iff.mpr ⟨e.symm, by simp⟩
  exact (isMDR_iff_of_isMonomialEquivalent hp.isMonomialEquivalent).symm

/-- For prime $p$ and $t \ge 1$, $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ is MDR if and only if
its socle code $C_{\mathrm{soc}} \le (\mathbb{Z}/p\mathbb{Z})^\iota$ is MDS. -/
theorem isMDR_iff_isMDS_socleCode {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod (p ^ t)) ι) :
    IsMDR C ↔ IsMDS (C.socleCode ht) := by
  have hp : p.Prime := Fact.out
  have hne : C ≠ ⊥ ↔ C.socleCode ht ≠ ⊥ := by
    refine not_congr ⟨fun h ↦ by rw [h, socleCode_bot ht hp.ne_zero], fun h ↦ ?_⟩
    rw [pRank_eq_zero_iff, pRank_eq_finrank_socleCode ht C, h, finrank_bot]
  rw [isMDR_def, isMDS_def, hne, pRank_eq_finrank_socleCode ht C,
    hammingMinDist_socleCode ht hp.ne_zero C]

/-- For prime $p$, $t \ge 1$, and finite $\iota$, a linear code
$C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ has cardinality $(p^t)^{r_p(C)}$ if and only if its free
rank equals its rank: $u_p(t - 1, C) = r_p(C)$. -/
theorem natCard_eq_pow_mul_pRank_iff_ulmInvariant_eq {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Finite ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    Nat.card C = (p ^ t) ^ AddCommGroup.pRank C p ↔
      AddCommGroup.ulmInvariant C p (t - 1) = AddCommGroup.pRank C p := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  have htm : t - 1 = m := by omega
  have hsplit (f : ℕ → ℕ) :
      ∑ j ∈ Finset.range t, f j = (∑ j ∈ Finset.range m, f j) + f (t - 1) := by
    conv_lhs => rw [hm, Finset.sum_range_succ]
    rw [htm]
  rw [natCard_eq_pow_factorization C, ← pow_mul,
    (Nat.pow_right_injective hp.two_le).eq_iff, ← sum_succ_mul_ulmInvariant_eq_factorization C,
    ← sum_ulmInvariant_eq_pRank C, Finset.mul_sum]
  constructor
  · intro hsum
    have hsub : ∀ j ∈ Finset.range t,
        (j + 1) * AddCommGroup.ulmInvariant C p j ≤ t * AddCommGroup.ulmInvariant C p j :=
      fun j hj ↦ Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)
    have hzero : ∑ j ∈ Finset.range t,
        (t - (j + 1)) * AddCommGroup.ulmInvariant C p j = 0 := by
      have heq_sub : ∑ j ∈ Finset.range t,
          (t * AddCommGroup.ulmInvariant C p j -
            (j + 1) * AddCommGroup.ulmInvariant C p j) = 0 := by
        rw [Finset.sum_tsub_distrib _ hsub, hsum, Nat.sub_self]
      simpa [Nat.sub_mul] using heq_sub
    rw [Finset.sum_eq_zero_iff] at hzero
    have hrest : ∑ j ∈ Finset.range m, AddCommGroup.ulmInvariant C p j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hmj := hzero j (Finset.mem_range.mpr (by omega))
      exact (Nat.mul_eq_zero.mp hmj).resolve_left (by omega)
    rw [hsplit (fun j ↦ AddCommGroup.ulmInvariant C p j), hrest, zero_add]
  · intro hu
    have hs := hsplit (fun j ↦ AddCommGroup.ulmInvariant C p j)
    rw [← hu] at hs
    have hsum0 : ∑ j ∈ Finset.range m, AddCommGroup.ulmInvariant C p j = 0 := by omega
    have hrest : ∀ j ∈ Finset.range m, AddCommGroup.ulmInvariant C p j = 0 :=
      Finset.sum_eq_zero_iff.mp hsum0
    rw [hsplit (fun j ↦ (j + 1) * AddCommGroup.ulmInvariant C p j),
      hsplit (fun j ↦ t * AddCommGroup.ulmInvariant C p j)]
    have h1 : ∑ j ∈ Finset.range m, (j + 1) * AddCommGroup.ulmInvariant C p j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hrest j hj, mul_zero]
    have h2 : ∑ j ∈ Finset.range m, t * AddCommGroup.ulmInvariant C p j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hrest j hj, mul_zero]
    rw [h1, h2, zero_add, zero_add, Nat.sub_add_cancel ht]

/-- A free linear code $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ (with $|C| = (p^t)^{r_p(C)}$) is
MDR if and only if it attains the nonlinear Singleton bound
$|C| = (p^t)^{|\iota| - d_H(C) + 1}$. -/
theorem isMDR_iff_natCard_eq_of_isFree {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod (p ^ t)) ι}
    (hfree : Nat.card C = (p ^ t) ^ AddCommGroup.pRank C p) :
    IsMDR C ↔
      Nat.card C =
        (p ^ t) ^ (Fintype.card ι - (C : Set (ι → ZMod (p ^ t))).hammingMinDist + 1) := by
  have hp : p.Prime := Fact.out
  have hpow1 : 1 < p ^ t := one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp ht)
  rw [hfree, (Nat.pow_right_injective hpow1).eq_iff]
  by_cases hC : C = ⊥
  · subst hC
    have hbot : (⊥ : LinearCode (ZMod (p ^ t)) ι) = ⊥ := rfl
    rw [(pRank_eq_zero_iff _).mp hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]
    simp
  · rw [isMDR_iff_of_ne_bot hC]
    obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    have hnt : (C : Set (ι → ZMod (p ^ t))).Nontrivial := ⟨0, C.zero_mem, x, hxC, hx0.symm⟩
    have hd_pos : 0 < (C : Set (ι → ZMod (p ^ t))).hammingMinDist :=
      Set.hammingMinDist_pos_iff.mpr hnt
    have hd_le : (C : Set (ι → ZMod (p ^ t))).hammingMinDist ≤ Fintype.card ι :=
      Set.hammingMinDist_le_card
    omega

end SingletonMDR

/-! ### 5. Free subcode of free rank `k₁` and concrete `ZMod 4` witnesses -/

section FreeSubcode

private lemma smul_cast_eq_val_smul {p t : ℕ} (hp : p ≠ 0) {M : Type*} [AddCommGroup M]
    [Module (ZMod (p ^ t)) M] (a : ZMod p) (w : M) :
    (a.cast : ZMod (p ^ t)) • w = a.val • w := by
  have : NeZero p := ⟨hp⟩
  rw [ZMod.cast_eq_val a, Nat.cast_smul_eq_nsmul]

private lemma zmod_smul_eq_val_smul {p : ℕ} (hp : p ≠ 0) {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] (a : ZMod p) (w : M) :
    a • w = a.val • w := by
  have : NeZero p := ⟨hp⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [Nat.cast_smul_eq_nsmul]

/-- Every linear code $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ of free rank $k_1 = u_p(t - 1, C)$
admits an injective $(\mathbb{Z}/p^t\mathbb{Z})$-linear map
$(\mathbb{Z}/p^t\mathbb{Z})^{k_1} \hookrightarrow C$. -/
theorem exists_injective_linearMap_of_freeRank {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Finite ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    ∃ φ : (Fin (AddCommGroup.ulmInvariant C p (t - 1)) → ZMod (p ^ t)) →ₗ[ZMod (p ^ t)] C,
      Function.Injective φ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let k₁ := AddCommGroup.ulmInvariant C p (t - 1)
  let N := AddCommGroup.nsmulSubgroup C (p ^ (t - 1))
  have hN_kill : ∀ w : N, p • w = 0 := fun w ↦ by
    rcases AddCommGroup.mem_nsmulSubgroup_iff.mp w.property with ⟨y, hy⟩
    apply Subtype.ext
    apply Subtype.ext
    change p • (w.val : ι → ZMod (p ^ t)) = 0
    have hy' : p ^ (t - 1) • (y : ι → ZMod (p ^ t)) = w.val :=
      congrArg (fun z : C ↦ (z : ι → ZMod (p ^ t))) hy
    rw [← hy', ← mul_nsmul', ← pow_succ', Nat.sub_add_cancel ht]
    exact pow_nsmul_eq_zero_ambient y.val
  let _ : Module (ZMod p) N := AddCommGroup.zmodModule hN_kill
  classical
  let _ : Fintype N := Fintype.ofFinite N
  have : Module.Finite (ZMod p) N := ⟨⟨Finset.univ, by ext x; simp⟩⟩
  have hfin : Module.finrank (ZMod p) N = k₁ := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := N)
    rw [ZMod.card p, ← Nat.card_eq_fintype_card, natCard_nsmul_primePow_sub_one C] at hc
    exact (Nat.pow_right_injective hp.two_le hc).symm
  let b₀ := Module.Basis.ofVectorSpace (ZMod p) N
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) N) :=
    Finite.of_injective _ b₀.injective
  let instF := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex (ZMod p) N)
  have hcard_b : @Fintype.card _ instF = k₁ := by
    rw [← @Nat.card_eq_fintype_card _ instF, ← Module.finrank_eq_nat_card_basis b₀, hfin]
  let b := b₀.reindex (@Fintype.equivFinOfCardEq _ instF k₁ hcard_b)
  let bVec : Fin k₁ → N := fun j ↦ b.repr.toEquiv.symm (Finsupp.single j 1)
  have hpre : ∀ j : Fin k₁, ∃ v : C, p ^ (t - 1) • v = (bVec j).val :=
    fun j ↦ AddCommGroup.mem_nsmulSubgroup_iff.mp (bVec j).property
  choose v hv using hpre
  let φ : (Fin k₁ → ZMod (p ^ t)) →ₗ[ZMod (p ^ t)] C :=
    Fintype.linearCombination (ZMod (p ^ t)) v
  refine ⟨φ, (injective_iff_map_eq_zero φ).mpr fun c hc ↦ ?_⟩
  by_contra hc0
  obtain ⟨r, -, hrc_ne, hrc_kill⟩ := exists_pow_nsmul_ne_zero_and_nsmul_eq_zero hc0
  have ha_ex : ∀ j : Fin k₁, ∃ a : ZMod p, ZMod.primePowMulHom p t ht a = (p ^ r • c) j := by
    intro j
    apply (ZMod.mem_range_primePowMulHom_iff ht hp.ne_zero).mpr
    have hmul := congrFun hrc_kill j
    simpa [Pi.smul_apply, nsmul_eq_mul] using hmul
  choose a ha using ha_ex
  have h1 : p ^ r • φ c = 0 := by rw [hc, nsmul_zero]
  rw [← map_nsmul] at h1
  have hsum0 : ∑ j : Fin k₁, ((a j).cast : ZMod (p ^ t)) • (bVec j).val = 0 := by
    have hphi : φ (p ^ r • c) = ∑ j : Fin k₁, ((a j).cast : ZMod (p ^ t)) • (bVec j).val := by
      simp only [φ, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ha j, ZMod.primePowMulHom_apply, mul_smul, ← hv j, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul]
    rwa [hphi] at h1
  have hsumN : ∑ j : Fin k₁, a j • bVec j = 0 := by
    apply Subtype.ext
    change N.subtype (∑ j : Fin k₁, a j • bVec j) = 0
    rw [map_sum]
    have hterm : ∀ j : Fin k₁, (a j • bVec j).val = ((a j).cast : ZMod (p ^ t)) • (bVec j).val :=
      fun j ↦ by
        rw [zmod_smul_eq_val_smul hp.ne_zero (a j) (bVec j),
          smul_cast_eq_val_smul hp.ne_zero (a j) (bVec j).val]
        rfl
    simp_rw [show ∀ j, N.subtype (a j • bVec j) = (a j • bVec j).val from fun _ ↦ rfl, hterm]
    exact hsum0
  have ha0 : ∀ j : Fin k₁, a j = 0 := by
    let rAdd := b.repr.toAddEquiv
    have hr_smul : ∀ (s : ZMod p) (w : N), rAdd (s • w) = s • rAdd w := fun s w ↦ by
      simp [rAdd]
    have hrepr : ∑ j : Fin k₁, a j • Finsupp.single j (1 : ZMod p) = 0 := by
      have hr : rAdd (∑ j : Fin k₁, a j • bVec j) = 0 := by rw [hsumN, map_zero]
      rw [map_sum] at hr
      simp_rw [hr_smul] at hr
      simpa [rAdd, bVec] using hr
    have hval : ∀ (s : Finset (Fin k₁)) (j₀ : Fin k₁),
        (∑ j ∈ s, a j • Finsupp.single j (1 : ZMod p)) j₀ = if j₀ ∈ s then a j₀ else 0 := by
      intro s j₀
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, add_apply, smul_apply, ih]
        by_cases hj : j₀ = j
        · subst hj
          simp [Finsupp.single_eq_same, ite_eq_right_iff.mpr (fun h ↦ absurd h hjs)]
        · simp [Finsupp.single_eq_of_ne hj, hj]
    intro j₀
    have hj := congrArg (fun f : Fin k₁ →₀ ZMod p ↦ f j₀) hrepr
    rw [hval Finset.univ j₀, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j₀) h)] at hj
    exact hj
  refine hrc_ne (funext fun j ↦ ?_)
  rw [← ha j, ha0 j, map_zero, Pi.zero_apply]

/-- Every linear code $C \le (\mathbb{Z}/p^t\mathbb{Z})^\iota$ of free rank $k_1 = u_p(t - 1, C)$
contains a free linear subcode $D \le C$ of rank $k_1$ and cardinality $p^{t k_1}$. -/
theorem exists_free_subcode_of_freeRank {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Finite ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    ∃ D ≤ C, AddCommGroup.pRank D p = AddCommGroup.ulmInvariant C p (t - 1) ∧
      Nat.card D = (p ^ t) ^ AddCommGroup.ulmInvariant C p (t - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  obtain ⟨φ, hφ⟩ := exists_injective_linearMap_of_freeRank ht C
  let ψ : (Fin (AddCommGroup.ulmInvariant C p (t - 1)) → ZMod (p ^ t)) →ₗ[ZMod (p ^ t)]
      (ι → ZMod (p ^ t)) := C.subtype.comp φ
  have hψ : Function.Injective ψ := Subtype.val_injective.comp hφ
  let D : LinearCode (ZMod (p ^ t)) ι := LinearMap.range ψ
  let e : (Fin (AddCommGroup.ulmInvariant C p (t - 1)) → ZMod (p ^ t)) ≃+ D :=
    (LinearEquiv.ofInjective ψ hψ).toAddEquiv
  refine ⟨D, LinearMap.range_le_iff_comap.mpr (by ext x; simp [ψ]), ?_, ?_⟩
  · rw [← AddCommGroup.pRank_congr e p, AddCommGroup.pRank_pi]
    have hdvd : p ∣ p ^ t := dvd_pow_self p (Nat.pos_iff_ne_zero.mp ht)
    simp [AddCommGroup.pRank_zmod hp, hdvd]
  · rw [← Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]

end FreeSubcode

end TauCeti.LinearCode

namespace InformationTheory.Coding

open TauCeti

section ZModFourWitnesses

private def zmodFourNonFreeCode : LinearCode (ZMod (2 ^ 2)) (Fin 2) :=
  Submodule.span (ZMod (2 ^ 2)) {![1, 1], ![2, 0]}

private def zmodFourNonMDRCode : LinearCode (ZMod (2 ^ 2)) (Fin 2) :=
  Submodule.span (ZMod (2 ^ 2)) {![1, 0]}

private lemma zmod4_two_mul_eq_zero_iff (d : ZMod (2 ^ 2)) :
    (2 : ZMod (2 ^ 2)) * d = 0 ↔ d = 0 ∨ d = 2 := by
  revert d; decide

private lemma mem_zmodFourNonFreeCode_iff (x : Fin 2 → ZMod (2 ^ 2)) :
    x ∈ zmodFourNonFreeCode ↔ (2 : ZMod (2 ^ 2)) * (x 0 - x 1) = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hx
    · rintro y (rfl | rfl) <;> decide
    · intro u v _ _ hu hv
      have hsum : (u + v) 0 - (u + v) 1 = (u 0 - u 1) + (v 0 - v 1) := by
        simp only [Pi.add_apply]; ring
      rw [hsum, mul_add, hu, hv, add_zero]
    · intro a u _ hu
      have hsm : (a • u) 0 - (a • u) 1 = a * (u 0 - u 1) := by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hsm, mul_left_comm, hu, mul_zero]
  · intro h
    rcases (zmod4_two_mul_eq_zero_iff _).mp h with h0 | h2
    · have hx : x = x 1 • (![1, 1] : Fin 2 → ZMod (2 ^ 2)) := by
        ext i; fin_cases i <;> simp [sub_eq_zero.mp h0]
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hx : x = x 1 • (![1, 1] : Fin 2 → ZMod (2 ^ 2)) + ![2, 0] := by
        rw [funext_iff, Fin.forall_fin_two]
        have hx0 : x 0 = x 1 + 2 := by rw [← h2]; ring
        exact ⟨by simp [hx0], by simp⟩
      rw [hx]
      have h11 : (![1, 1] : Fin 2 → ZMod (2 ^ 2)) ∈ zmodFourNonFreeCode :=
        Submodule.subset_span (by simp)
      have h20 : (![2, 0] : Fin 2 → ZMod (2 ^ 2)) ∈ zmodFourNonFreeCode :=
        Submodule.subset_span (by simp)
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h11) h20

private def zmodFourNonFreeCodeEquiv :
    (ZMod (2 ^ 2) × ZMod 2) ≃+ zmodFourNonFreeCode where
  toFun p := ⟨p.1 • ![1, 1] + (p.2.cast : ZMod (2 ^ 2)) • ![2, 0],
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
  invFun x := (x.val 1, ((x.val 0 - x.val 1).val / 2 : ℕ))
  left_inv p := by
    rcases p with ⟨a, b⟩
    have hdiff : (a • (![1, 1] : Fin 2 → ZMod (2 ^ 2)) +
        (b.cast : ZMod (2 ^ 2)) • (![2, 0] : Fin 2 → ZMod (2 ^ 2))) 0 -
        (a • (![1, 1] : Fin 2 → ZMod (2 ^ 2)) +
        (b.cast : ZMod (2 ^ 2)) • (![2, 0] : Fin 2 → ZMod (2 ^ 2))) 1 =
        (b.cast : ZMod (2 ^ 2)) * 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]
      ring
    ext
    · simp
    · dsimp only
      rw [hdiff]
      clear a hdiff
      revert b; decide
  right_inv x := by
    apply Subtype.ext
    have hx := (mem_zmodFourNonFreeCode_iff x.val).mp x.property
    rcases (zmod4_two_mul_eq_zero_iff _).mp hx with h0 | h2
    · rw [funext_iff, Fin.forall_fin_two]
      exact ⟨by simp [sub_eq_zero.mp h0], by simp⟩
    · rw [funext_iff, Fin.forall_fin_two]
      have hx0 : x.val 0 = x.val 1 + 2 := by rw [← h2]; ring
      have hval2 : ((ZMod.val (2 : ZMod (2 ^ 2)) / 2 : ℕ) : ZMod 2).cast *
          (2 : ZMod (2 ^ 2)) = 2 := by decide
      exact ⟨by simp [hx0, hval2], by simp [h2]⟩
  map_add' p q := by
    apply Subtype.ext
    rcases p with ⟨a₁, b₁⟩
    rcases q with ⟨a₂, b₂⟩
    have hb : (((b₁ + b₂).cast : ZMod (2 ^ 2)) * 2) =
        (b₁.cast : ZMod (2 ^ 2)) * 2 + (b₂.cast : ZMod (2 ^ 2)) * 2 := by
      revert b₁ b₂; decide
    change (a₁ + a₂) • (![1, 1] : Fin 2 → ZMod (2 ^ 2)) +
        ((b₁ + b₂).cast : ZMod (2 ^ 2)) • ![2, 0] =
      (a₁ • ![1, 1] + (b₁.cast : ZMod (2 ^ 2)) • ![2, 0]) +
      (a₂ • ![1, 1] + (b₂.cast : ZMod (2 ^ 2)) • ![2, 0])
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
      rw [hb]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]

/-- Over $\mathbb{Z}/4\mathbb{Z}$ at length $2$, the non-free linear code
$C = \mathrm{span}_{\mathbb{Z}/4\mathbb{Z}}\{(1, 1), (2, 0)\}$ has cardinality `8`, rank `2`,
free rank `1`, $d_H(C) = d_H(S(C)) = 1$, and $8 \neq 4^2$. -/
theorem witness_zmodFourNonFreeCode :
    let C : LinearCode (ZMod (2 ^ 2)) (Fin 2) :=
      Submodule.span (ZMod (2 ^ 2)) {![1, 1], ![2, 0]}
    Nat.card C = 8 ∧
      AddCommGroup.pRank C 2 = 2 ∧
      AddCommGroup.ulmInvariant C 2 1 = 1 ∧
      (C : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 1 ∧
      (C.socle : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 1 ∧
      Nat.card C ≠ (2 ^ 2) ^ AddCommGroup.pRank C 2 := by
  change Nat.card zmodFourNonFreeCode = 8 ∧
    AddCommGroup.pRank zmodFourNonFreeCode 2 = 2 ∧
    AddCommGroup.ulmInvariant zmodFourNonFreeCode 2 1 = 1 ∧
    (zmodFourNonFreeCode : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 1 ∧
    (zmodFourNonFreeCode.socle : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 1 ∧
    Nat.card zmodFourNonFreeCode ≠ (2 ^ 2) ^ AddCommGroup.pRank zmodFourNonFreeCode 2
  have hcard : Nat.card zmodFourNonFreeCode = 8 := by
    rw [← Nat.card_congr zmodFourNonFreeCodeEquiv.toEquiv, Nat.card_prod, Nat.card_zmod,
      Nat.card_zmod]
    norm_num
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hrk : AddCommGroup.pRank zmodFourNonFreeCode 2 = 2 := by
    rw [← AddCommGroup.pRank_congr zmodFourNonFreeCodeEquiv 2, AddCommGroup.pRank_prod,
      AddCommGroup.pRank_zmod hp2, AddCommGroup.pRank_zmod hp2]
    simp
  have hk1 : AddCommGroup.ulmInvariant zmodFourNonFreeCode 2 1 = 1 := by
    rw [← AddCommGroup.ulmInvariant_congr zmodFourNonFreeCodeEquiv 2 1,
      AddCommGroup.ulmInvariant_prod hp2 1, AddCommGroup.ulmInvariant_zmod_prime_pow hp2 hp2 2 1,
      AddCommGroup.ulmInvariant_zmod hp2 1, hp2.factorization_self]
    simp
  have h20 : (![2, 0] : Fin 2 → ZMod (2 ^ 2)) ∈ zmodFourNonFreeCode :=
    Submodule.subset_span (by simp)
  have h20_ne : (![2, 0] : Fin 2 → ZMod (2 ^ 2)) ≠ 0 := by
    intro h
    have h0 : (2 : ZMod (2 ^ 2)) = 0 := by simpa using congrFun h 0
    exact absurd h0 (by decide)
  have hwt : hammingNorm (![2, 0] : Fin 2 → ZMod (2 ^ 2)) = 1 := by decide
  have hd : (zmodFourNonFreeCode : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 1 := by
    have hpos : 0 < (zmodFourNonFreeCode : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist :=
      Set.hammingMinDist_pos_iff.mpr ⟨0, zmodFourNonFreeCode.zero_mem, ![2, 0], h20, h20_ne.symm⟩
    have hle : (zmodFourNonFreeCode : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist ≤ 1 :=
      hwt ▸ Set.hammingMinDist_le_hammingNorm zmodFourNonFreeCode.zero_mem h20 h20_ne
    omega
  refine ⟨hcard, hrk, hk1, hd, ?_, ?_⟩
  · rw [zmodFourNonFreeCode.hammingMinDist_socle, hd]
  · rw [hcard, hrk]; decide

private def zmodFourRepetitionCodeEquiv :
    ZMod (2 ^ 2) ≃+ repetitionCode (ZMod (2 ^ 2)) (Fin 2) where
  toFun a := ⟨Function.const (Fin 2) a, (mem_repetitionCode _ _).mpr ⟨a, rfl⟩⟩
  invFun x := x.val 0
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨a, ha⟩ := (mem_repetitionCode _ _).mp x.property
    apply Subtype.ext
    dsimp only
    rw [← ha]
    rfl
  map_add' _ _ := rfl

/-- Over $\mathbb{Z}/4\mathbb{Z}$ at length $2$, the repetition code
`repetitionCode (ZMod (2 ^ 2)) (Fin 2)` has cardinality `4`, is free of rank $k_1 = K = 1$
with $d_H = 2$, is MDR, and has socle code equal to the binary repetition code (which is MDS). -/
theorem witness_zmodFourRepetitionCode :
    let C : LinearCode (ZMod (2 ^ 2)) (Fin 2) := repetitionCode (ZMod (2 ^ 2)) (Fin 2)
    Nat.card C = 4 ∧
      AddCommGroup.pRank C 2 = 1 ∧
      AddCommGroup.ulmInvariant C 2 1 = 1 ∧
      (C : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 2 ∧
      C.IsMDR ∧
      C.socleCode (by omega : 1 ≤ 2) = Submodule.span (ZMod 2) {![1, 1]} ∧
      IsMDS (C.socleCode (by omega : 1 ≤ 2)) := by
  let C : LinearCode (ZMod (2 ^ 2)) (Fin 2) := repetitionCode (ZMod (2 ^ 2)) (Fin 2)
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨hp2⟩
  have : Fact (1 < 2 ^ 2) := ⟨by decide⟩
  have hcard : Nat.card C = 4 := by
    rw [← Nat.card_congr zmodFourRepetitionCodeEquiv.toEquiv, Nat.card_zmod]
    norm_num
  have hrk : AddCommGroup.pRank C 2 = 1 := by
    rw [← AddCommGroup.pRank_congr zmodFourRepetitionCodeEquiv 2, AddCommGroup.pRank_zmod hp2]
    simp
  have hk1 : AddCommGroup.ulmInvariant C 2 1 = 1 := by
    rw [← AddCommGroup.ulmInvariant_congr zmodFourRepetitionCodeEquiv 2 1,
      AddCommGroup.ulmInvariant_zmod_prime_pow hp2 hp2 2 1]
    simp
  have hd : (C : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 2 := by
    dsimp only [C]
    rw [hammingMinDist_repetitionCode, Fintype.card_fin]
  have hne : C ≠ ⊥ := by
    intro h
    have : Nat.card C = 1 := by rw [h]; exact AddSubgroup.card_bot
    omega
  have hmdr : C.IsMDR := by
    rw [LinearCode.isMDR_iff_of_ne_bot hne, hrk, hd, Fintype.card_fin]
  have hsoc : C.socleCode (by omega : 1 ≤ 2) = Submodule.span (ZMod 2) {![1, 1]} := by
    ext u
    dsimp only [C]
    rw [LinearCode.mem_socleCode_iff, mem_repetitionCode, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨u 0, ?_⟩
      have h0 : ZMod.primePowMulHom 2 2 (by omega) (u 0) = a :=
        (congrFun ha 0).symm
      have h1 : ZMod.primePowMulHom 2 2 (by omega) (u 1) = a :=
        (congrFun ha 1).symm
      have hu : u 1 = u 0 :=
        ZMod.primePowMulHom_injective (by omega) hp2.ne_zero (h1.trans h0.symm)
      rw [funext_iff, Fin.forall_fin_two]
      exact ⟨by simp, by simp [hu]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨(a.cast : ZMod (2 ^ 2)) * 2, ?_⟩
      rw [funext_iff, Fin.forall_fin_two]
      exact ⟨by simp, by simp⟩
  have hmds : IsMDS (C.socleCode (by omega : 1 ≤ 2)) :=
    (LinearCode.isMDR_iff_isMDS_socleCode (by omega : 1 ≤ 2) C).mp hmdr
  exact ⟨hcard, hrk, hk1, hd, hmdr, hsoc, hmds⟩

/-- Over $\mathbb{Z}/4\mathbb{Z}$ at length $2$, the linear code
$\mathrm{span}_{\mathbb{Z}/4\mathbb{Z}}\{(1, 0)\}$ is nonzero with $d_H = 1$ yet is not MDR. -/
theorem witness_zmodFourNonMDRCode :
    let C : LinearCode (ZMod (2 ^ 2)) (Fin 2) := Submodule.span (ZMod (2 ^ 2)) {![1, 0]}
    C ≠ ⊥ ∧
      (C : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 1 ∧
      ¬ C.IsMDR := by
  change zmodFourNonMDRCode ≠ ⊥ ∧
    (zmodFourNonMDRCode : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 1 ∧
    ¬ zmodFourNonMDRCode.IsMDR
  have h10 : (![1, 0] : Fin 2 → ZMod (2 ^ 2)) ∈ zmodFourNonMDRCode :=
    Submodule.subset_span (Set.mem_singleton _)
  have h10_ne : (![1, 0] : Fin 2 → ZMod (2 ^ 2)) ≠ 0 := by
    intro h
    have h0 : (1 : ZMod (2 ^ 2)) = 0 := by simpa using congrFun h 0
    exact absurd h0 (by decide)
  have hne : zmodFourNonMDRCode ≠ ⊥ := fun h ↦ h10_ne (by simpa [h] using h10)
  have hd : (zmodFourNonMDRCode : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist = 1 := by
    have hpos : 0 < (zmodFourNonMDRCode : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist :=
      Set.hammingMinDist_pos_iff.mpr ⟨0, zmodFourNonMDRCode.zero_mem, ![1, 0], h10, h10_ne.symm⟩
    have hwt : hammingNorm (![1, 0] : Fin 2 → ZMod (2 ^ 2)) = 1 := by decide
    have hle : (zmodFourNonMDRCode : Set (Fin 2 → ZMod (2 ^ 2))).hammingMinDist ≤ 1 :=
      hwt ▸ Set.hammingMinDist_le_hammingNorm zmodFourNonMDRCode.zero_mem h10 h10_ne
    omega
  have e : ZMod (2 ^ 2) ≃+ zmodFourNonMDRCode :=
    { toFun := fun a ↦ ⟨a • ![1, 0], Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
      invFun := fun x ↦ x.val 0
      left_inv := fun a ↦ by simp
      right_inv := fun x ↦ by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
        have h0 : x.val 0 = a := by simpa using (congrFun ha 0).symm
        apply Subtype.ext
        change x.val 0 • (![1, 0] : Fin 2 → ZMod (2 ^ 2)) = x.val
        rw [h0, ha]
      map_add' := fun a b ↦ Subtype.ext (by simp [add_smul]) }
  have hrk : AddCommGroup.pRank zmodFourNonMDRCode 2 = 1 := by
    rw [← AddCommGroup.pRank_congr e 2, AddCommGroup.pRank_zmod Nat.prime_two]
    simp
  refine ⟨hne, hd, fun h ↦ ?_⟩
  have hsum := h.pRank_add_hammingMinDist
  rw [hrk, Fintype.card_fin] at hsum
  omega

end ZModFourWitnesses

end InformationTheory.Coding

end
