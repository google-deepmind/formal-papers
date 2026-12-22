module

public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.GruenbergResidual
public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.MalcevPolycyclic
public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.RationalFitting
public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.SplitConjugacy

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup

/-!
# Uniform Good-Prime Splitting for Finite `p`-Quotients of Mal'cev Polycyclic Groups

Given a virtually polycyclic group `G` with Mal'cev normal subgroups `F ≤ H ◁ G` (finite-index
polycyclic `H`, torsion-free finitely generated nilpotent `F`, `[H, H] ≤ F`, torsion-free `H / F`),
this module constructs a single prime `p` and a uniform central cyclic length `R : ℕ` such that for
every normal subgroup `N ◁ G` contained in `F` with `F ⧸ N` a finite `p`-group, the quotient
`G ⧸ N` admits a subgroup `Dbar` supplementing `F ⧸ N` whose intersection `Cbar := Dbar ⊓ (H ⧸ N)`
is finitely generated nilpotent with a `CentralCyclicSeries` of length `R`, has no `p'`-torsion,
and has finite index in `Dbar` coprime to `p`.

## Main declarations

* `PaperLib.exists_good_prime_splitting`: uniform good-prime splitting and central cyclic series
  for all finite `p`-quotients `G ⧸ N` (`N ≤ F`).

## References

* D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series **361**, Cambridge
  University Press, 2009, Ch. 4.
* P. Hall, *Nilpotent Groups*, Canadian Mathematical Congress Summer Seminar, Edmonton, 1957.
-/

public section

open scoped commutatorElement Pointwise

namespace PaperLib

section Helpers

private lemma mem_sup_of_normal {G : Type*} [Group G] {H N : Subgroup G} [N.Normal]
    {x : G} (hx : x ∈ H ⊔ N) : ∃ h ∈ H, ∃ n ∈ N, h * n = x := by
  have hx' : x ∈ (H : Set G) * (N : Set G) := by
    rw [← Subgroup.mul_normal H N]; exact hx
  exact Set.mem_mul.mp hx'

private lemma char_in_normal_is_normal {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    (K : Subgroup H) [K.Characteristic] : (K.map H.subtype).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  rcases hx with ⟨y, hy, rfl⟩
  let φ : H ≃* H :=
    { toFun := fun z ↦ ⟨g * z.val * g⁻¹, ‹H.Normal›.conj_mem z.val z.property g⟩
      invFun := fun z ↦ ⟨g⁻¹ * z.val * g, by simpa using ‹H.Normal›.conj_mem z.val z.property g⁻¹⟩
      left_inv := fun z ↦ Subtype.ext (by change g⁻¹ * (g * z.val * g⁻¹) * g = z.val; group)
      right_inv := fun z ↦ Subtype.ext (by change g * (g⁻¹ * z.val * g) * g⁻¹ = z.val; group)
      map_mul' := fun a b ↦ Subtype.ext (by
        change g * (a.val * b.val) * g⁻¹ = (g * a.val * g⁻¹) * (g * b.val * g⁻¹); group) }
  have hfix := Subgroup.Characteristic.fixed ‹K.Characteristic› φ⁻¹
  have hy' : φ y ∈ K :=
    (congrArg (fun S : Subgroup H ↦ φ y ∈ S) hfix).mp (by simpa using hy)
  exact ⟨φ y, hy', rfl⟩

private lemma isPGroup_surj_pow {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) {n : ℕ} (hcop : p.Coprime n) (x : P) :
    ∃ y : P, y ^ n = x := by
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hP
  have hpe : x ^ (p ^ e) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact he ▸ orderOf_dvd_natCard x
  have hcop_pe : Nat.Coprime n (p ^ e) := (hcop.pow_left e).symm
  have hbez : (1 : ℤ) = (n : ℤ) * Nat.gcdA n (p ^ e) + (p ^ e : ℤ) * Nat.gcdB n (p ^ e) := by
    have h := Nat.gcd_eq_gcd_ab n (p ^ e)
    rwa [hcop_pe.gcd_eq_one, Nat.cast_one] at h
  have hpe' : x ^ ((p : ℤ) ^ e) = 1 := by rw [← Nat.cast_pow, zpow_natCast, hpe]
  refine ⟨x ^ (Nat.gcdA n (p ^ e)), ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm,
    show (n : ℤ) * Nat.gcdA n (p ^ e) = 1 - ((p : ℤ) ^ e) * Nat.gcdB n (p ^ e) by linarith,
    zpow_sub, zpow_one, zpow_mul, hpe', one_zpow, inv_one, mul_one]

private lemma isPGroup_of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsPGroup p G) : IsPGroup p H := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨n, hn⟩ := hG x
  exact ⟨n, by rw [← map_pow, hn, map_one]⟩

private def centralCyclicSeries_of_mulEquiv {G H : Type*} [Group G] [Group H] {r : ℕ}
    (e : G ≃* H) (S : CentralCyclicSeries G r) : CentralCyclicSeries H r where
  sub := fun i ↦ (S.sub i).map e.toMonoidHom
  gen := fun j ↦ e (S.gen j)
  bot_eq := by rw [S.bot_eq, Subgroup.map_bot]
  top_eq := by rw [S.top_eq, Subgroup.map_top_of_surjective _ e.surjective]
  mono := fun j ↦ Subgroup.map_mono (S.mono j)
  normal := fun i ↦ (S.normal i).map e.toMonoidHom e.surjective
  central := fun j x hx g ↦ by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := e.surjective g
    exact ⟨⁅a, b⁆, S.central j a ha b, map_commutatorElement e.toMonoidHom a b⟩
  gen_mem := fun j ↦ ⟨S.gen j, S.gen_mem j, rfl⟩
  gen_cover := fun j x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨u, hu, k, rfl⟩ := S.gen_cover j a ha
    exact ⟨e u, ⟨u, hu, rfl⟩, k, by rw [map_mul, map_zpow]; rfl⟩

private noncomputable def segment_of_quotient_centralCyclicSeries {G : Type*} [Group G]
    (B : Subgroup G) [B.Normal] {r : ℕ} (S : CentralCyclicSeries (G ⧸ B) r) :
    SegmentCentralCyclicSeries G B ⊤ r where
  sub := fun i ↦ (S.sub i).comap (QuotientGroup.mk' B)
  gen := fun j ↦ (QuotientGroup.mk'_surjective B (S.gen j)).choose
  bot_eq := by
    ext x
    simp only [Subgroup.mem_comap, S.bot_eq, Subgroup.mem_bot, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  top_eq := by simp [S.top_eq]
  mono := fun j x hx ↦ S.mono j hx
  normal := fun i ↦ (S.normal i).comap (QuotientGroup.mk' B)
  central := fun j x hx g ↦ by
    change QuotientGroup.mk' B ⁅x, g⁆ ∈ S.sub j.castSucc
    rw [map_commutatorElement]
    exact S.central j (QuotientGroup.mk' B x) hx (QuotientGroup.mk' B g)
  gen_mem := fun j ↦ by
    change QuotientGroup.mk' B _ ∈ S.sub j.succ
    rw [(QuotientGroup.mk'_surjective B (S.gen j)).choose_spec]
    exact S.gen_mem j
  gen_cover := fun j x hx ↦ by
    obtain ⟨u_bar, hu_bar, k, hk⟩ := S.gen_cover j (QuotientGroup.mk' B x) hx
    let g_j : G := (QuotientGroup.mk'_surjective B (S.gen j)).choose
    have hg_j : QuotientGroup.mk' B g_j = S.gen j :=
      (QuotientGroup.mk'_surjective B (S.gen j)).choose_spec
    refine ⟨x * (g_j ^ k)⁻¹, ?_, k, by change x = x * (g_j ^ k)⁻¹ * g_j ^ k; group⟩
    change QuotientGroup.mk' B (x * (g_j ^ k)⁻¹) ∈ S.sub j.castSucc
    rw [map_mul, map_inv, map_zpow, hg_j, hk, mul_inv_cancel_right]
    exact hu_bar

private def centralCyclicSeries_of_quotient_bot {G : Type*} [Group G] {r : ℕ}
    (S : CentralCyclicSeries (G ⧸ (⊥ : Subgroup G)) r) : CentralCyclicSeries G r :=
  centralCyclicSeries_of_mulEquiv (QuotientGroup.quotientBot) S

private lemma comm_map_on_quotient {E : Type*} [Group E] (A B : Subgroup E)
    [A.Normal] [B.Normal] (_hAB : A ≤ B)
    (hBab : ∀ u ∈ B, ∀ v ∈ B, ⁅u, v⁆ ∈ A) (x : E) :
    let Q := B ⧸ A.subgroupOf B
    ∃ φ : Q →* Q, ∀ b : B, φ (QuotientGroup.mk b) =
      QuotientGroup.mk ⟨⁅x, b.val⁆, by
        rw [commutatorElement_def]
        exact B.mul_mem (‹B.Normal›.conj_mem b.val b.property x) (B.inv_mem b.property)⟩ := by
  intro Q
  have hmem : ∀ b : B, ⁅x, b.val⁆ ∈ B := fun b ↦ by
    rw [commutatorElement_def]
    exact B.mul_mem (‹B.Normal›.conj_mem b.val b.property x) (B.inv_mem b.property)
  let ψ : B →* Q :=
    { toFun := fun b ↦ QuotientGroup.mk ⟨⁅x, b.val⁆, hmem b⟩
      map_one' := by
        change QuotientGroup.mk (⟨⁅x, (1 : E)⁆, hmem 1⟩ : B) = 1
        rw [QuotientGroup.eq_one_iff]
        change ⁅x, (1 : E)⁆ ∈ A
        simp
      map_mul' := fun u v ↦ by
        change QuotientGroup.mk (⟨⁅x, u.val * v.val⁆, _⟩ : B) =
          QuotientGroup.mk (⟨⁅x, u.val⁆, hmem u⟩ : B) * QuotientGroup.mk (⟨⁅x, v.val⁆, hmem v⟩ : B)
        rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
        change (⁅x, u.val * v.val⁆)⁻¹ * (⁅x, u.val⁆ * ⁅x, v.val⁆) ∈ A
        have hxv : x * v.val * x⁻¹ ∈ B := ‹B.Normal›.conj_mem v.val v.property x
        let π := QuotientGroup.mk' A
        have hπ_ab : ∀ a ∈ B, ∀ b ∈ B, π a * π b = π b * π a := fun a ha b hb ↦ by
          rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
            QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact hBab a ha b hb
        have hπ_eq : π ⁅x, u.val * v.val⁆ = π (⁅x, u.val⁆ * ⁅x, v.val⁆) := by
          simp only [commutatorElement_def, map_mul, map_inv]
          have hc1' : (π v.val)⁻¹ * (π u.val)⁻¹ = (π u.val)⁻¹ * (π v.val)⁻¹ := by
            rw [← map_inv, ← map_inv]; exact hπ_ab _ (B.inv_mem v.property) _ (B.inv_mem u.property)
          have hc2' : (π x * π v.val * (π x)⁻¹) * (π u.val)⁻¹ =
              (π u.val)⁻¹ * (π x * π v.val * (π x)⁻¹) := by
            have := hπ_ab _ hxv _ (B.inv_mem u.property)
            simpa [map_mul, map_inv] using this
          calc π x * (π u.val * π v.val) * (π x)⁻¹ * (π u.val * π v.val)⁻¹
              = (π x * π u.val * (π x)⁻¹) * ((π x * π v.val * (π x)⁻¹) * ((π v.val)⁻¹ *
                  (π u.val)⁻¹)) := by
                group
            _ = (π x * π u.val * (π x)⁻¹) * (((π x * π v.val * (π x)⁻¹) * (π u.val)⁻¹) *
                (π v.val)⁻¹) := by
                rw [hc1']; group
            _ = (π x * π u.val * (π x)⁻¹) * (((π u.val)⁻¹ * (π x * π v.val * (π x)⁻¹)) *
                (π v.val)⁻¹) := by
                rw [hc2']
            _ = π x * π u.val * (π x)⁻¹ * (π u.val)⁻¹ * (π x * π v.val * (π x)⁻¹ *
                (π v.val)⁻¹) := by
                group
        have h1 : π ((⁅x, u.val * v.val⁆)⁻¹ * (⁅x, u.val⁆ * ⁅x, v.val⁆)) = 1 := by
          rw [map_mul, map_inv, hπ_eq, inv_mul_cancel]
        rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1 }
  have hker : A.subgroupOf B ≤ ψ.ker := fun a ha ↦ by
    change QuotientGroup.mk (⟨⁅x, a.val⁆, hmem a⟩ : B) = 1
    rw [QuotientGroup.eq_one_iff]
    change ⁅x, a.val⁆ ∈ A
    rw [commutatorElement_def]
    exact A.mul_mem (‹A.Normal›.conj_mem a.val ha x) (A.inv_mem ha)
  exact ⟨QuotientGroup.lift (A.subgroupOf B) ψ hker, fun _ ↦ rfl⟩

private lemma descent_step_split {Gbar : Type*} [Group Gbar] {k : ℕ}
    (Hbar Fbar Ulo B₀ Uhi C_hi : Subgroup Gbar)
    [Ulo.Normal] [B₀.Normal] [Uhi.Normal] [Fbar.Normal]
    (hFbar_le_Hbar : Fbar ≤ Hbar) (hUhi_le_Fbar : Uhi ≤ Fbar)
    (hUlo_le_B₀ : Ulo ≤ B₀) (hB₀_le_Uhi : B₀ ≤ Uhi)
    (hUhi_le_Chi : Uhi ≤ C_hi) (hChi_le_H : C_hi ≤ Hbar)
    (hChi_sup_F : C_hi ⊔ Fbar = Hbar)
    (hFbar_fin : Finite Fbar)
    (hcomm_Hbar : commutator Hbar ≤ Fbar.subgroupOf Hbar)
    (hFbar_cent : ∀ f ∈ Fbar, ∀ u ∈ Uhi, ⁅f, u⁆ ∈ Ulo)
    (M : Fin k → Subgroup Gbar) (a_bar : Fin k → Gbar)
    (ha_H : ∀ m : Fin k, a_bar m ∈ Hbar)
    (hMle : ∀ m : Fin k, M m ≤ Uhi)
    (hMH : ∀ m : Fin k, ∀ h ∈ Hbar, ∀ x ∈ M m, h * x * h⁻¹ ∈ M m)
    (hUhi_decomp : Uhi = B₀ ⊔ ⨆ m : Fin k, M m)
    (hMbar_surj : ∀ (m : Fin k) (y : Gbar), y ∈ M m →
      ∃ z ∈ M m, ⁅a_bar m, z⁆ * y⁻¹ ∈ Ulo)
    (hChi_nil : Group.IsNilpotent (C_hi ⧸ Uhi.subgroupOf C_hi))
    (hChi_conj : ∀ g : Gbar, ∃ f ∈ Fbar,
      C_hi.map (MulAut.conj g).toMonoidHom = C_hi.map (MulAut.conj f).toMonoidHom)
    (hChi_self : ∀ h ∈ Hbar, C_hi.map (MulAut.conj h).toMonoidHom = C_hi → h ∈ C_hi) :
    ∃ C_lo : Subgroup Gbar,
      B₀ ≤ C_lo ∧ C_lo ≤ C_hi ∧
      C_lo ⊔ Uhi = C_hi ∧ C_lo ⊓ Uhi = B₀ ∧
      C_lo ⊔ Fbar = Hbar ∧
      (∀ g : Gbar, ∃ f ∈ Fbar,
        C_lo.map (MulAut.conj g).toMonoidHom = C_lo.map (MulAut.conj f).toMonoidHom) ∧
      (∀ h ∈ Hbar, C_lo.map (MulAut.conj h).toMonoidHom = C_lo → h ∈ C_lo) := by
  classical
  have hB₀_le_Chi : B₀ ≤ C_hi := hB₀_le_Uhi.trans hUhi_le_Chi
  let B_in : Subgroup C_hi := B₀.subgroupOf C_hi
  have hB_in_norm : B_in.Normal := Subgroup.normal_subgroupOf
  let E := C_hi ⧸ B_in
  let qE : C_hi →* E := QuotientGroup.mk' B_in
  let Wbar : Fin (k + 1) → Subgroup Gbar := fun m ↦
    B₀ ⊔ ⨆ (j : Fin k) (_ : j.val < m.val), M j
  have hWbar_le_Uhi : ∀ m : Fin (k + 1), Wbar m ≤ Uhi := fun m ↦
    sup_le hB₀_le_Uhi (iSup₂_le fun j _ ↦ hMle j)
  have hWbar_Hinv : ∀ m : Fin (k + 1), ∀ h ∈ Hbar, ∀ x ∈ Wbar m, h * x * h⁻¹ ∈ Wbar m := by
    intro m h hh x hx
    have hle : Wbar m ≤ (Wbar m).comap (MulAut.conj h).toMonoidHom := by
      refine sup_le ?_ (iSup₂_le fun j hj ↦ ?_)
      · intro u hu; exact Subgroup.mem_sup_left (‹B₀.Normal›.conj_mem u hu h)
      · intro u hu
        exact Subgroup.mem_sup_right
          (le_iSup₂ (f := fun (j : Fin k) (_ : j.val < m.val) ↦ M j) j hj (hMH j h hh u hu))
    exact hle hx
  let M_E : Fin (k + 1) → Subgroup E := fun m ↦ ((Wbar m).subgroupOf C_hi).map qE
  have hME_0 : M_E 0 = ⊥ := eq_bot_iff.mpr (by
    rintro _ ⟨a, ha, rfl⟩
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have hW0 : Wbar 0 = B₀ := by simp [Wbar]
    change a.val ∈ B₀
    exact hW0 ▸ ha)
  have hME_mono : ∀ m : Fin k, M_E m.castSucc ≤ M_E m.succ := fun m ↦
    Subgroup.map_mono (Subgroup.subgroupOf_mono C_hi
      (sup_le_sup_left (iSup₂_le fun j hj ↦
        le_iSup₂ (f := fun (j : Fin k) (_ : j.val < m.succ.val) ↦ M j) j
          (Nat.lt_succ_of_lt hj)) _))
  have hME_norm : ∀ m : Fin (k + 1), (M_E m).Normal := fun m ↦ by
    have hWn : ((Wbar m).subgroupOf C_hi).Normal :=
      ⟨fun a ha g ↦ hWbar_Hinv m g.val (hChi_le_H g.property) a.val ha⟩
    exact hWn.map qE (QuotientGroup.mk'_surjective B_in)
  have hWlast : Wbar (Fin.last k) = Uhi := by
    rw [hUhi_decomp]
    exact congrArg (B₀ ⊔ ·) (le_antisymm (iSup₂_le fun j _ ↦ le_iSup _ j) (iSup_le fun j ↦
      le_iSup₂ (f := fun (j : Fin k) (_ : j.val < (Fin.last k).val) ↦ M j) j j.isLt))
  have hME_fin : Finite (M_E (Fin.last k)) := by
    have hWfin : Finite ((Wbar (Fin.last k)).subgroupOf C_hi) := by
      refine Finite.of_injective
        (fun a : (Wbar (Fin.last k)).subgroupOf C_hi ↦
          (⟨a.val.val, hUhi_le_Fbar (hWlast ▸ a.property)⟩ : Fbar))
        (fun a b h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
    exact Finite.of_surjective (qE.subgroupMap _) (qE.subgroupMap_surjective _)
  have hME_ab : ∀ m : Fin k, ∀ u ∈ M_E m.succ, ∀ v ∈ M_E m.succ, ⁅u, v⁆ ∈ M_E m.castSucc := by
    rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_commutatorElement]
    have hc : ⁅a.val, b.val⁆ ∈ Ulo :=
      hFbar_cent a.val (hUhi_le_Fbar (hWbar_le_Uhi m.succ ha)) b.val (hWbar_le_Uhi m.succ hb)
    exact ⟨⁅a, b⁆, Subgroup.mem_sup_left (hUlo_le_B₀ hc), rfl⟩
  have hME_comm : ∀ m : Fin k, ∀ g ∈ commutator E, ∀ u ∈ M_E m.succ,
      ⁅g, u⁆ ∈ M_E m.castSucc := by
    have hmapC : (commutator C_hi).map qE = commutator E := by
      have htop : (⊤ : Subgroup C_hi).map qE = ⊤ :=
        Subgroup.map_top_of_surjective qE (QuotientGroup.mk'_surjective B_in)
      simpa [commutator_def, htop] using
        Subgroup.map_commutator (⊤ : Subgroup C_hi) (⊤ : Subgroup C_hi) qE
    intro m g hg u hu
    rw [← hmapC] at hg
    obtain ⟨d, hd, rfl⟩ := hg
    obtain ⟨a, ha, rfl⟩ := hu
    rw [← map_commutatorElement]
    have hdF : d.val ∈ Fbar := by
      have hle : (commutator C_hi).map (Subgroup.inclusion hChi_le_H) ≤ commutator Hbar := by
        rw [commutator_def, Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact hcomm_Hbar (hle ⟨d, hd, rfl⟩)
    have hc : ⁅d.val, a.val⁆ ∈ Ulo := hFbar_cent d.val hdF a.val (hWbar_le_Uhi m.succ ha)
    exact ⟨⁅d, a⁆, Subgroup.mem_sup_left (hUlo_le_B₀ hc), rfl⟩
  have hME_Mk : ∀ m : Fin k, ∀ u ∈ M_E (Fin.last k), ∀ v ∈ M_E m.succ,
      ⁅u, v⁆ ∈ M_E m.castSucc := by
    rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_commutatorElement]
    have hc : ⁅a.val, b.val⁆ ∈ Ulo :=
      hFbar_cent a.val (hUhi_le_Fbar (hWlast ▸ ha)) b.val (hWbar_le_Uhi m.succ hb)
    exact ⟨⁅a, b⁆, Subgroup.mem_sup_left (hUlo_le_B₀ hc), rfl⟩
  let ψ_nil : C_hi →* E ⧸ M_E (Fin.last k) := (QuotientGroup.mk' (M_E (Fin.last k))).comp qE
  have hψ_nil_ker : ψ_nil.ker = Uhi.subgroupOf C_hi := by
    ext a
    simp only [MonoidHom.mem_ker, ψ_nil, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, M_E,
      Subgroup.mem_map]
    constructor
    · rintro ⟨b, hb, hba⟩
      have hdiff : b⁻¹ * a ∈ B_in := QuotientGroup.eq.mp hba
      have ha_eq : a.val = b.val * (b⁻¹ * a).val := by simp
      rw [ha_eq]
      exact Uhi.mul_mem (hWlast ▸ hb) (hB₀_le_Uhi hdiff)
    · intro ha; exact ⟨a, hWlast.symm ▸ ha, rfl⟩
  let eE_quot : (C_hi ⧸ Uhi.subgroupOf C_hi) ≃* (E ⧸ M_E (Fin.last k)) :=
    (QuotientGroup.quotientMulEquivOfEq hψ_nil_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ_nil
        ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective B_in)))
  have hE_nil : Group.IsNilpotent (E ⧸ M_E (Fin.last k)) := by
    have : Group.IsNilpotent (C_hi ⧸ Uhi.subgroupOf C_hi) := hChi_nil
    exact Group.nilpotent_of_mulEquiv eE_quot
  have hx_ex : ∀ m : Fin k, ∃ x : C_hi, ∃ f ∈ Fbar, x.val * f = a_bar m := fun m ↦ by
    have hm : a_bar m ∈ C_hi ⊔ Fbar := by rw [hChi_sup_F]; exact ha_H m
    obtain ⟨x, hx, f, hf, hxf⟩ := mem_sup_of_normal hm
    exact ⟨⟨x, hx⟩, f, hf, hxf⟩
  choose xC fC hfC hxC_eq using hx_ex
  have hME_fix : ∀ m : Fin k, ∀ u ∈ M_E m.succ,
      ⁅qE (xC m), u⁆ ∈ M_E m.castSucc → u ∈ M_E m.castSucc := by
    intro m
    have : (M_E m.castSucc).Normal := hME_norm m.castSucc
    have : (M_E m.succ).Normal := hME_norm m.succ
    obtain ⟨φ, hφ⟩ := comm_map_on_quotient (M_E m.castSucc) (M_E m.succ)
      (hME_mono m) (hME_ab m) (qE (xC m))
    have hφ_surj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a_u, ha_u, rfl⟩ := hu
      have hWsucc : Wbar m.succ = Wbar m.castSucc ⊔ M m := by
        refine le_antisymm ?_ (sup_le (sup_le_sup_left (iSup₂_le fun j hj ↦
          le_iSup₂ (f := fun (j : Fin k) (_ : j.val < m.succ.val) ↦ M j) j
            (Nat.lt_succ_of_lt hj)) _)
          (le_sup_of_le_right
            (le_iSup₂ (f := fun (j : Fin k) (_ : j.val < m.succ.val) ↦ M j) m
              (Nat.lt_succ_self m.val))))
        refine sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun j hj ↦ ?_)
        by_cases hlt : j.val < m.val
        · exact (le_iSup₂ (f := fun (j : Fin k) (_ : j.val < m.castSucc.val) ↦ M j) j hlt).trans
            (le_sup_right.trans le_sup_left)
        · have hjm : j = m := Fin.ext (by simp at hj; omega)
          rw [hjm]; exact le_sup_right
      have ha_in : a_u.val ∈ Wbar m.castSucc ⊔ M m := hWsucc ▸ ha_u
      have hM_norm_aux : ∀ y ∈ Wbar m.castSucc ⊔ M m,
          ∃ w ∈ Wbar m.castSucc, ∃ y' ∈ M m, w * y' = y := by
        intro y hy
        have hle : Wbar m.castSucc ⊔ M m ≤
            { carrier := {t : Gbar | ∃ w ∈ Wbar m.castSucc, ∃ y' ∈ M m, w * y' = t}
              one_mem' := ⟨1, (Wbar m.castSucc).one_mem, 1, (M m).one_mem, mul_one 1⟩
              mul_mem' := by
                rintro _ _ ⟨w₁, hw₁, y₁, hy₁, rfl⟩ ⟨w₂, hw₂, y₂, hy₂, rfl⟩
                have hcomm : ⁅y₁, w₂⁆ ∈ Ulo :=
                  hFbar_cent y₁ (hUhi_le_Fbar (hMle m hy₁)) w₂ (hWbar_le_Uhi m.castSucc hw₂)
                have hrel : (w₁ * y₁) * (w₂ * y₂) =
                    (w₁ * w₂ * (w₂⁻¹ * ⁅y₁, w₂⁆ * w₂)) * (y₁ * y₂) := by
                  simp only [commutatorElement_def]; group
                refine ⟨w₁ * w₂ * (w₂⁻¹ * ⁅y₁, w₂⁆ * w₂),
                  (Wbar m.castSucc).mul_mem ((Wbar m.castSucc).mul_mem hw₁ hw₂)
                    (Subgroup.mem_sup_left (hUlo_le_B₀ (by
                      simpa using ‹Ulo.Normal›.conj_mem _ hcomm w₂⁻¹))),
                  y₁ * y₂, (M m).mul_mem hy₁ hy₂, hrel.symm⟩
              inv_mem' := by
                rintro _ ⟨w₁, hw₁, y₁, hy₁, rfl⟩
                have hcomm : ⁅y₁⁻¹, w₁⁻¹⁆ ∈ Ulo :=
                  hFbar_cent y₁⁻¹ (hUhi_le_Fbar (hMle m ((M m).inv_mem hy₁)))
                    w₁⁻¹ (hWbar_le_Uhi m.castSucc ((Wbar m.castSucc).inv_mem hw₁))
                have hrel : (w₁ * y₁)⁻¹ = (⁅y₁⁻¹, w₁⁻¹⁆ * w₁⁻¹) * y₁⁻¹ := by
                  simp only [commutatorElement_def]; group
                refine ⟨⁅y₁⁻¹, w₁⁻¹⁆ * w₁⁻¹,
                  (Wbar m.castSucc).mul_mem (Subgroup.mem_sup_left (hUlo_le_B₀ hcomm))
                    ((Wbar m.castSucc).inv_mem hw₁),
                  y₁⁻¹, (M m).inv_mem hy₁, hrel.symm⟩ } := by
          refine sup_le ?_ ?_
          · intro w hw; exact ⟨w, hw, 1, (M m).one_mem, mul_one w⟩
          · intro y' hy'; exact ⟨1, (Wbar m.castSucc).one_mem, y', hy', one_mul y'⟩
        exact hle hy
      obtain ⟨w, hwW, y', hy'M, hwy'⟩ := hM_norm_aux a_u.val ha_in
      obtain ⟨z', hz'M, hact⟩ := hMbar_surj m y' hy'M
      have hz'W : z' ∈ Wbar m.succ := hWsucc ▸ Subgroup.mem_sup_right hz'M
      have hz'Chi : z' ∈ C_hi := hUhi_le_Chi (hWbar_le_Uhi m.succ hz'W)
      let zE : M_E m.succ := ⟨qE ⟨z', hz'Chi⟩, ⟨⟨z', hz'Chi⟩, hz'W, rfl⟩⟩
      refine ⟨QuotientGroup.mk zE, ?_⟩
      rw [hφ zE, QuotientGroup.eq]
      change ⁅qE (xC m), qE ⟨z', hz'Chi⟩⁆⁻¹ * qE a_u ∈ M_E m.castSucc
      rw [← map_commutatorElement, ← map_inv, ← map_mul]
      have hcomm_diff : ⁅(xC m).val, z'⁆⁻¹ * ⁅a_bar m, z'⁆ ∈ Ulo := by
        have hxf := hxC_eq m
        have hfz : ⁅fC m, z'⁆ ∈ Ulo :=
          hFbar_cent (fC m) (hfC m) z' (hWbar_le_Uhi m.succ hz'W)
        have hrel : ⁅(xC m).val, z'⁆⁻¹ * ⁅a_bar m, z'⁆ =
            (z' * (xC m).val * z'⁻¹) * ⁅fC m, z'⁆ * (z' * (xC m).val * z'⁻¹)⁻¹ := by
          rw [← hxf]; simp only [commutatorElement_def]; group
        rw [hrel]
        exact ‹Ulo.Normal›.conj_mem _ hfz (z' * (xC m).val * z'⁻¹)
      have hmemW : ⁅(xC m).val, z'⁆⁻¹ * a_u.val ∈ Wbar m.castSucc := by
        have h1 : ⁅(xC m).val, z'⁆⁻¹ * a_u.val =
            (⁅(xC m).val, z'⁆⁻¹ * w * ⁅(xC m).val, z'⁆) *
            (⁅(xC m).val, z'⁆⁻¹ * ⁅a_bar m, z'⁆) *
            (⁅a_bar m, z'⁆⁻¹ * (⁅a_bar m, z'⁆ * y'⁻¹)⁻¹ * ⁅a_bar m, z'⁆) := by
          rw [← hwy']; group
        have hcomm_H : ⁅(xC m).val, z'⁆⁻¹ ∈ Hbar := by
          refine Hbar.inv_mem ?_
          rw [commutatorElement_def]
          have hxH : (xC m).val ∈ Hbar := hChi_le_H (xC m).property
          have hzH : z' ∈ Hbar := hFbar_le_Hbar (hUhi_le_Fbar (hMle m hz'M))
          exact Hbar.mul_mem (Hbar.mul_mem (Hbar.mul_mem hxH hzH) (Hbar.inv_mem hxH))
            (Hbar.inv_mem hzH)
        have h2 : ⁅(xC m).val, z'⁆⁻¹ * w * ⁅(xC m).val, z'⁆ ∈ Wbar m.castSucc := by
          simpa using hWbar_Hinv m.castSucc ⁅(xC m).val, z'⁆⁻¹ hcomm_H w hwW
        have h3 : ⁅a_bar m, z'⁆⁻¹ * (⁅a_bar m, z'⁆ * y'⁻¹)⁻¹ * ⁅a_bar m, z'⁆ ∈ Ulo := by
          simpa using ‹Ulo.Normal›.conj_mem _ (Ulo.inv_mem hact) ⁅a_bar m, z'⁆⁻¹
        rw [h1]
        exact (Wbar m.castSucc).mul_mem
          ((Wbar m.castSucc).mul_mem h2 (Subgroup.mem_sup_left (hUlo_le_B₀ hcomm_diff)))
          (Subgroup.mem_sup_left (hUlo_le_B₀ h3))
      exact ⟨⁅xC m, ⟨z', hz'Chi⟩⁆⁻¹ * a_u, hmemW, rfl⟩
    have hMfin_m : Finite (M_E m.succ) := by
      have hle : M_E m.succ ≤ M_E (Fin.last k) := by
        have hmon : ∀ a b : Fin (k + 1), a ≤ b → M_E a ≤ M_E b := by
          intro a b hab
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
          induction t generalizing b with
          | zero => have : a = b := Fin.ext (by omega); rw [this]
          | succ t iht =>
            let b' : Fin k := ⟨a.val + t, by omega⟩
            have hb' : b'.succ = b := Fin.ext (by simp [b']; omega)
            exact (iht b'.castSucc (Fin.le_def.mpr (by simp [b'])) (by simp [b'])).trans
              (hb' ▸ hME_mono b')
        exact hmon m.succ (Fin.last k) (Fin.le_last _)
      exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective _)
    have hQfin : Finite (M_E m.succ ⧸ (M_E m.castSucc).subgroupOf (M_E m.succ)) :=
      Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
    have hφ_inj : Function.Injective φ := Finite.injective_iff_surjective.mpr hφ_surj
    intro u hu hcomm_in
    have h1 : φ (QuotientGroup.mk ⟨u, hu⟩) = 1 := by
      rw [hφ ⟨u, hu⟩, QuotientGroup.eq_one_iff]
      exact hcomm_in
    have h2 : (QuotientGroup.mk ⟨u, hu⟩ :
        M_E m.succ ⧸ (M_E m.castSucc).subgroupOf (M_E m.succ)) = 1 :=
      hφ_inj (h1.trans (map_one φ).symm)
    exact (QuotientGroup.eq_one_iff (⟨u, hu⟩ : M_E m.succ)).mp h2
  obtain ⟨⟨C_E, hCE_sup, hCE_inf⟩, hCE_conj, hCE_self⟩ :=
    multi_step_splitting_and_conjugacy M_E hME_0 hME_mono hME_norm hME_fin hME_ab
      hME_comm hME_Mk hE_nil (fun m ↦ qE (xC m)) hME_fix
  let C_lo_in : Subgroup C_hi := C_E.comap qE
  let C_lo : Subgroup Gbar := C_lo_in.map C_hi.subtype
  have hClo_le_Chi : C_lo ≤ C_hi := by rintro _ ⟨a, _, rfl⟩; exact a.property
  have hB₀_le_Clo : B₀ ≤ C_lo := fun b hb ↦ by
    refine ⟨⟨b, hB₀_le_Chi hb⟩, ?_, rfl⟩
    change qE ⟨b, hB₀_le_Chi hb⟩ ∈ C_E
    have hq1 : qE ⟨b, hB₀_le_Chi hb⟩ = 1 :=
      (QuotientGroup.eq_one_iff (⟨b, hB₀_le_Chi hb⟩ : C_hi)).mpr hb
    rw [hq1]
    exact C_E.one_mem
  have hClo_sup_Uhi : C_lo ⊔ Uhi = C_hi := by
    refine le_antisymm (sup_le hClo_le_Chi hUhi_le_Chi) fun g hg ↦ ?_
    have h1 : qE ⟨g, hg⟩ ∈ C_E ⊔ M_E (Fin.last k) := by rw [hCE_sup]; trivial
    have : (M_E (Fin.last k)).Normal := hME_norm (Fin.last k)
    obtain ⟨cE, hcE, _, ⟨u, huW, rfl⟩, hcu⟩ := mem_sup_of_normal h1
    have hgu : (⟨g, hg⟩ : C_hi) * u⁻¹ ∈ C_lo_in := by
      change qE (⟨g, hg⟩ * u⁻¹) ∈ C_E
      rw [map_mul, map_inv, ← hcu, mul_inv_cancel_right]; exact hcE
    have hg_eq : g = (⟨g, hg⟩ * u⁻¹).val * u.val := by simp
    rw [hg_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨_, hgu, rfl⟩)
      (Subgroup.mem_sup_right (hWlast ▸ huW))
  have hClo_inf_Uhi : C_lo ⊓ Uhi = B₀ := by
    refine le_antisymm ?_ (le_inf hB₀_le_Clo hB₀_le_Uhi)
    rintro g ⟨⟨a, haC, rfl⟩, haU⟩
    have hqa : qE a ∈ C_E ⊓ M_E (Fin.last k) := ⟨haC, ⟨a, hWlast.symm ▸ haU, rfl⟩⟩
    rw [hCE_inf, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hqa
    exact hqa
  have hClo_sup_F : C_lo ⊔ Fbar = Hbar := by
    refine le_antisymm (sup_le (hClo_le_Chi.trans hChi_le_H) hFbar_le_Hbar) ?_
    rw [← hChi_sup_F, ← hClo_sup_Uhi]
    exact sup_le (sup_le le_sup_left (hUhi_le_Fbar.trans le_sup_right)) le_sup_right
  have hClo_conj : ∀ g : Gbar, ∃ f ∈ Fbar,
      C_lo.map (MulAut.conj g).toMonoidHom = C_lo.map (MulAut.conj f).toMonoidHom := by
    intro g
    obtain ⟨f₁, hf₁F, hconj_hi⟩ := hChi_conj g
    let h : Gbar := f₁⁻¹ * g
    have hh_norm_Chi : C_hi.map (MulAut.conj h).toMonoidHom = C_hi := by
      have hcomp : (MulAut.conj h).toMonoidHom =
          (MulAut.conj f₁⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom := by
        ext x; simp [h, MulAut.conj_apply, mul_assoc]
      rw [hcomp, ← Subgroup.map_map, hconj_hi, Subgroup.map_map]
      have hid : (MulAut.conj f₁⁻¹).toMonoidHom.comp (MulAut.conj f₁).toMonoidHom =
          MonoidHom.id Gbar := by ext x; simp [MulAut.conj_apply]; group
      rw [hid, Subgroup.map_id]
    let C_lo' : Subgroup Gbar := C_lo.map (MulAut.conj h).toMonoidHom
    have hClo'_le : C_lo' ≤ C_hi := (Subgroup.map_mono hClo_le_Chi).trans hh_norm_Chi.le
    have hUhi_conj : Uhi.map (MulAut.conj h).toMonoidHom = Uhi := by
      ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ‹Uhi.Normal›.conj_mem a ha h
      · intro hx; exact ⟨h⁻¹ * x * h, by simpa using ‹Uhi.Normal›.conj_mem x hx h⁻¹, by group⟩
    have hClo'_sup : C_lo' ⊔ Uhi = C_hi := by
      rw [← hUhi_conj, ← Subgroup.map_sup, hClo_sup_Uhi, hh_norm_Chi]
    have hClo'_inf : C_lo' ⊓ Uhi = B₀ := by
      ext x
      simp only [Subgroup.mem_inf, C_lo', Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      constructor
      · rintro ⟨⟨a, haC, rfl⟩, haU⟩
        have haU' : a ∈ Uhi := by
          have : a = h⁻¹ * (h * a * h⁻¹) * h := by group
          rw [this]; simpa using ‹Uhi.Normal›.conj_mem _ haU h⁻¹
        exact ‹B₀.Normal›.conj_mem a (hClo_inf_Uhi ▸ ⟨haC, haU'⟩) h
      · intro hxB
        have hxB' : h⁻¹ * x * h ∈ B₀ := by simpa using ‹B₀.Normal›.conj_mem x hxB h⁻¹
        exact ⟨⟨h⁻¹ * x * h, hB₀_le_Clo hxB', by group⟩, hB₀_le_Uhi hxB⟩
    have hB₀_le_Clo' : B₀ ≤ C_lo' := fun b hb ↦ (hClo'_inf.symm ▸ hb).1
    let C_E' : Subgroup E := (C_lo'.subgroupOf C_hi).map qE
    have hCE'_sup : C_E' ⊔ M_E (Fin.last k) = ⊤ := by
      refine eq_top_iff.mpr fun q _ ↦ ?_
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective B_in q
      have ha : a.val ∈ C_lo' ⊔ Uhi := hClo'_sup.symm ▸ a.property
      obtain ⟨c, hc, u, hu, hcu⟩ := mem_sup_of_normal ha
      have ha_eq : a = ⟨c, hClo'_le hc⟩ * ⟨u, hUhi_le_Chi hu⟩ := Subtype.ext hcu.symm
      rw [ha_eq, map_mul]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨⟨c, hClo'_le hc⟩, hc, rfl⟩)
        (Subgroup.mem_sup_right ⟨⟨u, hUhi_le_Chi hu⟩, hWlast.symm ▸ hu, rfl⟩)
    have hCE'_inf : C_E' ⊓ M_E (Fin.last k) = ⊥ := eq_bot_iff.mpr (by
      rintro _ ⟨⟨a, haC', hqa⟩, ⟨b, hbW, hqb⟩⟩
      have hdiff : b⁻¹ * a ∈ B_in := QuotientGroup.eq.mp (hqb.trans hqa.symm)
      have haU : a.val ∈ Uhi := by
        have : a.val = b.val * (b⁻¹ * a).val := by simp
        rw [this]; exact Uhi.mul_mem (hWlast ▸ hbW) (hB₀_le_Uhi hdiff)
      have haB : a.val ∈ B₀ := hClo'_inf ▸ ⟨haC', haU⟩
      rw [Subgroup.mem_bot, ← hqa, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact haB)
    obtain ⟨_, ⟨f₂, hf₂W, rfl⟩, hconj_E⟩ := hCE_conj C_E C_E' hCE_sup hCE_inf hCE'_sup hCE'_inf
    have hf₂F : f₂.val ∈ Fbar := hUhi_le_Fbar (hWlast ▸ hf₂W)
    have hClo_f₂ : C_lo.map (MulAut.conj f₂.val).toMonoidHom = C_lo' := by
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨a, haC, rfl⟩
        have haChi : a ∈ C_hi := hClo_le_Chi haC
        have h1 : qE (f₂ * ⟨a, haChi⟩ * f₂⁻¹) ∈ C_E' := by
          rw [← hconj_E]
          refine ⟨qE ⟨a, haChi⟩, ?_, by simp [MulAut.conj_apply]⟩
          obtain ⟨a', ha', ha'e⟩ := haC
          have : a' = ⟨a, haChi⟩ := Subtype.ext ha'e
          exact this ▸ ha'
        obtain ⟨b, hbC', hbq⟩ := h1
        have hdiff : b⁻¹ * (f₂ * ⟨a, haChi⟩ * f₂⁻¹) ∈ B_in := QuotientGroup.eq.mp hbq
        have hx_eq : f₂.val * a * f₂.val⁻¹ = b.val * (b⁻¹ * (f₂ * ⟨a, haChi⟩ * f₂⁻¹)).val := by simp
        rw [hx_eq]
        exact C_lo'.mul_mem hbC' (hB₀_le_Clo' hdiff)
      · intro hx'
        have hxChi : x ∈ C_hi := hClo'_le hx'
        have h1 : qE ⟨x, hxChi⟩ ∈ C_E.map (MulAut.conj (qE f₂)).toMonoidHom := by
          rw [hconj_E]; exact ⟨⟨x, hxChi⟩, hx', rfl⟩
        obtain ⟨cE, hcE, hceq⟩ := h1
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective B_in cE
        have haClo : a.val ∈ C_lo := ⟨a, hcE, rfl⟩
        have hq_eq : qE (f₂ * a * f₂⁻¹) = qE ⟨x, hxChi⟩ := by
          rw [map_mul, map_mul, map_inv]
          simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, qE] using hceq
        have hdiff : (f₂ * a * f₂⁻¹)⁻¹ * ⟨x, hxChi⟩ ∈ B_in := QuotientGroup.eq.mp hq_eq
        let b : Gbar := a.val * (f₂.val⁻¹ * ((f₂.val * a.val * f₂.val⁻¹)⁻¹ * x) * f₂.val)
        have hbClo : b ∈ C_lo :=
          C_lo.mul_mem haClo (hB₀_le_Clo (by simpa using ‹B₀.Normal›.conj_mem _ hdiff f₂.val⁻¹))
        refine ⟨b, hbClo, ?_⟩
        change f₂.val * (a.val * (f₂.val⁻¹ *
            ((f₂.val * a.val * f₂.val⁻¹)⁻¹ * x) * f₂.val)) * f₂.val⁻¹ = x
        group
    refine ⟨f₁ * f₂.val, Fbar.mul_mem hf₁F hf₂F, ?_⟩
    have hcomp1 : (MulAut.conj (f₁ * f₂.val)).toMonoidHom =
        (MulAut.conj f₁).toMonoidHom.comp (MulAut.conj f₂.val).toMonoidHom := by
      ext x; simp [MulAut.conj_apply, mul_assoc]
    have hcomp2 : (MulAut.conj g).toMonoidHom =
        (MulAut.conj f₁).toMonoidHom.comp (MulAut.conj h).toMonoidHom := by
      ext x; simp [h, MulAut.conj_apply, mul_assoc]
    rw [hcomp1, hcomp2, ← Subgroup.map_map, ← Subgroup.map_map, hClo_f₂]
  have hClo_self : ∀ h ∈ Hbar, C_lo.map (MulAut.conj h).toMonoidHom = C_lo → h ∈ C_lo := by
    intro h hhH hnorm
    have hUhi_conj : Uhi.map (MulAut.conj h).toMonoidHom = Uhi := by
      ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ‹Uhi.Normal›.conj_mem a ha h
      · intro hx; exact ⟨h⁻¹ * x * h, by simpa using ‹Uhi.Normal›.conj_mem x hx h⁻¹, by group⟩
    have hh_norm_Chi : C_hi.map (MulAut.conj h).toMonoidHom = C_hi := by
      rw [← hClo_sup_Uhi, Subgroup.map_sup, hnorm, hUhi_conj]
    have hh_Chi : h ∈ C_hi := hChi_self h hhH hh_norm_Chi
    have hq_norm : qE ⟨h, hh_Chi⟩ ∈ Subgroup.normalizer (C_E : Set E) := by
      rw [Subgroup.mem_normalizer_iff]
      intro q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective B_in q
      change qE a ∈ C_E ↔ qE ⟨h, hh_Chi⟩ * qE a * (qE ⟨h, hh_Chi⟩)⁻¹ ∈ C_E
      rw [← map_inv, ← map_mul, ← map_mul]
      constructor
      · intro h1
        have hmem : h * a.val * h⁻¹ ∈ C_lo := by
          rw [← hnorm]; exact ⟨a.val, ⟨a, h1, rfl⟩, rfl⟩
        obtain ⟨b', hb'C, hbe⟩ := hmem
        have : ⟨h, hh_Chi⟩ * a * ⟨h, hh_Chi⟩⁻¹ = b' := Subtype.ext hbe.symm
        exact this ▸ hb'C
      · intro h1
        have hmem : (⟨h, hh_Chi⟩ * a * ⟨h, hh_Chi⟩⁻¹).val ∈ C_lo := ⟨_, h1, rfl⟩
        rw [← hnorm] at hmem
        obtain ⟨b, hbC, hbe⟩ := hmem
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hbe
        have hab : a.val = b := mul_left_cancel (mul_right_cancel hbe.symm)
        obtain ⟨b', hb'C, rfl⟩ := hbC
        have : a = b' := Subtype.ext hab
        exact this ▸ hb'C
    rw [hCE_self C_E hCE_sup hCE_inf] at hq_norm
    exact ⟨⟨h, hh_Chi⟩, hq_norm, rfl⟩
  exact ⟨C_lo, hB₀_le_Clo, hClo_le_Chi, hClo_sup_Uhi, hClo_inf_Uhi, hClo_sup_F, hClo_conj,
    hClo_self⟩

private lemma descent_step_series {Gbar : Type*} [Group Gbar] {r R_hi : ℕ}
    (Hbar Ulo B₀ Uhi C_hi C_lo : Subgroup Gbar)
    [Ulo.Normal] [B₀.Normal] [Uhi.Normal]
    (hUlo_le_B₀ : Ulo ≤ B₀) (hB₀_le_Uhi : B₀ ≤ Uhi)
    (hB₀_le_Clo : B₀ ≤ C_lo) (hClo_le_Chi : C_lo ≤ C_hi) (hChi_le_H : C_hi ≤ Hbar)
    (hClo_sup_Uhi : C_lo ⊔ Uhi = C_hi) (hClo_inf_Uhi : C_lo ⊓ Uhi = B₀)
    (B_flag : Fin (r + 1) → Subgroup Gbar) (b_gen : Fin r → Gbar)
    (hBf0 : B_flag 0 = Ulo) (hBftop : B_flag (Fin.last r) = B₀)
    (hBfmono : ∀ j : Fin r, B_flag j.castSucc ≤ B_flag j.succ)
    (hBfH : ∀ j : Fin (r + 1), ∀ h ∈ Hbar, ∀ x ∈ B_flag j, h * x * h⁻¹ ∈ B_flag j)
    (hBfcent : ∀ j : Fin r, ∀ h ∈ Hbar, ∀ x ∈ B_flag j.succ, ⁅x, h⁆ ∈ B_flag j.castSucc)
    (hbmem : ∀ j : Fin r, b_gen j ∈ B_flag j.succ)
    (hbcov : ∀ j : Fin r, ∀ x ∈ B_flag j.succ,
      ∃ u ∈ B_flag j.castSucc, ∃ n : ℤ, x = u * b_gen j ^ n)
    (S_hi : CentralCyclicSeries (C_hi ⧸ Uhi.subgroupOf C_hi) R_hi) :
    Nonempty (CentralCyclicSeries (C_lo ⧸ Ulo.subgroupOf C_lo) (r + R_hi)) := by
  let Qlo := C_lo ⧸ Ulo.subgroupOf C_lo
  let qlo : C_lo →* Qlo := QuotientGroup.mk' (Ulo.subgroupOf C_lo)
  let B_Qlo : Subgroup Qlo := (B₀.subgroupOf C_lo).map qlo
  have hB_Qlo_norm : B_Qlo.Normal :=
    (Subgroup.normal_subgroupOf : (B₀.subgroupOf C_lo).Normal).map qlo
      (QuotientGroup.mk'_surjective _)
  let ψ_top : C_lo →* C_hi ⧸ Uhi.subgroupOf C_hi :=
    (QuotientGroup.mk' (Uhi.subgroupOf C_hi)).comp (Subgroup.inclusion hClo_le_Chi)
  have hψ_top_ker : ψ_top.ker = B₀.subgroupOf C_lo := by
    ext a
    simp only [MonoidHom.mem_ker, ψ_top, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_inclusion]
    constructor
    · intro haU; exact hClo_inf_Uhi ▸ ⟨a.property, haU⟩
    · intro haB; exact hB₀_le_Uhi haB
  have hψ_top_surj : Function.Surjective ψ_top := fun q ↦ by
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have hg' : g ∈ C_lo ⊔ Uhi := hClo_sup_Uhi.symm ▸ hg
    obtain ⟨c, hc, u, hu, rfl⟩ := mem_sup_of_normal hg'
    refine ⟨⟨c, hc⟩, ?_⟩
    change QuotientGroup.mk (⟨c, hClo_le_Chi hc⟩ : C_hi) = QuotientGroup.mk ⟨c * u, hg⟩
    rw [QuotientGroup.eq]
    change c⁻¹ * (c * u) ∈ Uhi
    simpa using hu
  let ψ_Qlo : Qlo →* C_hi ⧸ Uhi.subgroupOf C_hi :=
    QuotientGroup.lift (Ulo.subgroupOf C_lo) ψ_top (fun a ha ↦ by
      rw [hψ_top_ker]; exact hUlo_le_B₀ ha)
  have hψ_Qlo_ker : ψ_Qlo.ker = B_Qlo := by
    ext q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have hq : ψ_Qlo (QuotientGroup.mk a) = ψ_top a := rfl
    simp only [MonoidHom.mem_ker, hq, B_Qlo, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    rw [← MonoidHom.mem_ker, hψ_top_ker]
    constructor
    · intro ha; exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hbB, hba⟩
      have hdiff : b⁻¹ * a ∈ Ulo.subgroupOf C_lo := QuotientGroup.eq.mp hba
      change a.val ∈ B₀
      have : a.val = b.val * (b⁻¹ * a).val := by simp
      rw [this]; exact B₀.mul_mem hbB (hUlo_le_B₀ hdiff)
  have hψ_Qlo_surj : Function.Surjective ψ_Qlo := fun q ↦ by
    obtain ⟨a, ha⟩ := hψ_top_surj q
    exact ⟨QuotientGroup.mk a, ha⟩
  let eTop : (Qlo ⧸ B_Qlo) ≃* (C_hi ⧸ Uhi.subgroupOf C_hi) :=
    (QuotientGroup.quotientMulEquivOfEq hψ_Qlo_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ_Qlo hψ_Qlo_surj)
  have S_top_quot : CentralCyclicSeries (Qlo ⧸ B_Qlo) R_hi :=
    centralCyclicSeries_of_mulEquiv eTop.symm S_hi
  let seg_top : SegmentCentralCyclicSeries Qlo B_Qlo ⊤ R_hi :=
    segment_of_quotient_centralCyclicSeries B_Qlo S_top_quot
  have hBf_le_Clo : ∀ j : Fin (r + 1), B_flag j ≤ C_lo := by
    have hmon : ∀ a b : Fin (r + 1), a ≤ b → B_flag a ≤ B_flag b := by
      intro a b hab
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
      induction t generalizing b with
      | zero => have : a = b := Fin.ext (by omega); rw [this]
      | succ t iht =>
        let b' : Fin r := ⟨a.val + t, by omega⟩
        have hb' : b'.succ = b := Fin.ext (by simp [b']; omega)
        exact (iht b'.castSucc (Fin.le_def.mpr (by simp [b'])) (by simp [b'])).trans
          (hb' ▸ hBfmono b')
    intro j
    exact (hBftop ▸ hmon j (Fin.last r) (Fin.le_last j)).trans hB₀_le_Clo
  let seg_bot : SegmentCentralCyclicSeries Qlo ⊥ B_Qlo r :=
    { sub := fun j ↦ ((B_flag j).subgroupOf C_lo).map qlo
      gen := fun j ↦ qlo ⟨b_gen j, hBf_le_Clo j.succ (hbmem j)⟩
      bot_eq := eq_bot_iff.mpr (by
        rintro _ ⟨a, ha, rfl⟩
        rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        change a.val ∈ Ulo
        exact hBf0 ▸ ha)
      top_eq := by simp [B_Qlo, hBftop]
      mono := fun j ↦ Subgroup.map_mono (Subgroup.subgroupOf_mono C_lo (hBfmono j))
      normal := fun j ↦ by
        have hjn : ((B_flag j).subgroupOf C_lo).Normal :=
          ⟨fun a ha g ↦ hBfH j g.val (hChi_le_H (hClo_le_Chi g.property)) a.val ha⟩
        exact hjn.map qlo (QuotientGroup.mk'_surjective _)
      central := fun j q hq g ↦ by
        obtain ⟨a, ha, rfl⟩ := hq
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ g
        rw [← map_commutatorElement]
        exact ⟨⁅a, b⁆, hBfcent j b.val (hChi_le_H (hClo_le_Chi b.property)) a.val ha, rfl⟩
      gen_mem := fun j ↦ ⟨⟨b_gen j, hBf_le_Clo j.succ (hbmem j)⟩, hbmem j, rfl⟩
      gen_cover := fun j q hq ↦ by
        obtain ⟨a, ha, rfl⟩ := hq
        obtain ⟨u, hu, m, hxm⟩ := hbcov j a.val ha
        let uC : C_lo := ⟨u, hBf_le_Clo j.castSucc hu⟩
        refine ⟨qlo uC, ⟨uC, hu, rfl⟩, m, ?_⟩
        rw [← map_zpow, ← map_mul]
        congr 1; apply Subtype.ext
        exact hxm }
  exact ⟨(seg_bot.append seg_top).toCentralCyclicSeries⟩

end Helpers

/-- **Uniform Good-Prime Splitting Theorem**:
Given a group `G` with Mal'cev normal subgroups `F ≤ H ◁ G` (finite-index polycyclic `H`,
torsion-free finitely generated nilpotent `F`, `[H, H] ≤ F`, torsion-free `H ⧸ F`), there exist
a prime `p` and a uniform length `R : ℕ` such that for every normal subgroup `N ◁ G` with `N ≤ F`
and `F ⧸ N` a finite `p`-group, the quotient `G ⧸ N` admits subgroups `Dbar, Cbar` such that:
1. `Dbar ⊔ (F ⧸ N) = ⊤`,
2. `Cbar = Dbar ⊓ (H ⧸ N)`,
3. `Cbar` has finite index in `Dbar` coprime to `p`,
4. `Cbar` has no `p'`-torsion, and
5. `Cbar` admits a `CentralCyclicSeries` of uniform length `R`. -/
theorem exists_good_prime_splitting {G : Type*} [Group G] (H F : Subgroup G)
    [H.Normal] [F.Normal] [H.FiniteIndex] [Group.IsPolycyclic H]
    (hFH : F ≤ H) [Group.IsNilpotent F]
    (hF_tf : ∀ x : F, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1)
    (hcommH : commutator H ≤ F.subgroupOf H)
    (hHF_tf : ∀ q : H ⧸ F.subgroupOf H, ∀ k : ℕ, 0 < k → q ^ k = 1 → q = 1) :
    ∃ (p R : ℕ) (_ : Fact p.Prime),
      ∀ (N : Subgroup G) [N.Normal],
        N ≤ F → Finite (F ⧸ N.subgroupOf F) → IsPGroup p (F ⧸ N.subgroupOf F) →
        let π := QuotientGroup.mk' N
        ∃ (Dbar Cbar : Subgroup (G ⧸ N)),
          Dbar ⊔ F.map π = ⊤ ∧
          Cbar = Dbar ⊓ H.map π ∧
          (Cbar.subgroupOf Dbar).FiniteIndex ∧
          Nat.Coprime p (Cbar.subgroupOf Dbar).index ∧
          HasNoPPrimeTorsion p Cbar ∧
          Nonempty (CentralCyclicSeries Cbar R) := by
  classical
  -- Step 1: Central cyclic series for the f.g. torsion-free abelian group H / F!
  have hHF_fg : Group.FG (H ⧸ F.subgroupOf H) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective (F.subgroupOf H))
  have hHF_ab : ∀ x y : H ⧸ F.subgroupOf H, x * y = y * x := fun x y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← commutatorElement_eq_one_iff_mul_comm]
    change QuotientGroup.mk ⁅u, v⁆ = (1 : H ⧸ F.subgroupOf H)
    rw [QuotientGroup.eq_one_iff]
    exact hcommH (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
  have hHF_nil : Group.IsNilpotent (H ⧸ F.subgroupOf H) := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨1, eq_bot_iff.mpr fun q hq ↦ ?_⟩
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero] at hq
    have hle : ⁅(⊤ : Subgroup (H ⧸ F.subgroupOf H)), (⊤ : Subgroup (H ⧸ F.subgroupOf H))⁆ ≤ ⊥ := by
      rw [Subgroup.commutator_le]
      intro x _ y _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hHF_ab x y
    exact hle hq
  obtain ⟨k, S_HF, _, _⟩ := exists_centralCyclicSeries_through (H := H ⧸ F.subgroupOf H) ⊥
  choose a ha using fun m : Fin k ↦ QuotientGroup.mk_surjective (s := F.subgroupOf H) (S_HF.gen m)
  have ha_gen : Subgroup.closure (Set.range a) ⊔ F.subgroupOf H = ⊤ := by
    refine eq_top_iff.mpr fun h _ ↦ ?_
    have hsub : ∀ j : Fin (k + 1), S_HF.sub j ≤
        (Subgroup.closure (Set.range a)).map (QuotientGroup.mk' (F.subgroupOf H)) := fun j ↦ by
      refine Fin.induction ?_ ?_ j
      · rw [S_HF.bot_eq]; exact bot_le
      · intro i ih q hq
        obtain ⟨u, hu, n, rfl⟩ := S_HF.gen_cover i q hq
        refine Subgroup.mul_mem _ (ih hu) ?_
        refine ⟨a i ^ n,
          Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩)) n, ?_⟩
        rw [map_zpow, QuotientGroup.mk'_apply, ha i]
    have h1 : QuotientGroup.mk' (F.subgroupOf H) h ∈
        (Subgroup.closure (Set.range a)).map (QuotientGroup.mk' (F.subgroupOf H)) :=
      hsub (Fin.last k) (S_HF.top_eq.symm ▸ Subgroup.mem_top _)
    obtain ⟨c, hc, hch⟩ := h1
    have hf : c⁻¹ * h ∈ F.subgroupOf H := QuotientGroup.eq.mp hch
    have heq : h = c * (c⁻¹ * h) := by group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hc) (Subgroup.mem_sup_right hf)
  -- Step 2: Upper central series U 0 ≤ U 1 ≤ ... ≤ U c = F of F (each G-normal)!
  obtain ⟨c, hc⟩ := Group.IsNilpotent.nilpotent' (G := F)
  let U : Fin (c + 1) → Subgroup G := fun i ↦ (Subgroup.upperCentralSeries F i.val).map F.subtype
  have hU_norm : ∀ i : Fin (c + 1), (U i).Normal := fun i ↦
    char_in_normal_is_normal (Subgroup.upperCentralSeries F i.val)
  have hU_bot : U 0 = ⊥ := by simp [U, Subgroup.upperCentralSeries_zero]
  have hU_top : U (Fin.last c) = F := by
    simp only [U, Fin.val_last, hc, Subgroup.map_top, Subgroup.range_subtype]
  have hU_le_F : ∀ i : Fin (c + 1), U i ≤ F := fun i ↦ by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hU_mono : ∀ i : Fin c, U i.castSucc ≤ U i.succ := fun i ↦
    Subgroup.map_mono (Subgroup.upperCentralSeries_mono F (Nat.le_succ i.val))
  -- Apply exists_good_prime_layer to each layer i : Fin c!
  have hlayer : ∀ i : Fin c,
      ∃ (r D : ℕ) (δ : Fin k → ℕ) (B₀ : Subgroup G) (B_flag : Fin (r + 1) → Subgroup G)
        (b_gen : Fin r → G) (M : Fin k → Subgroup G),
        0 < D ∧ (∀ m, 0 < δ m) ∧
        B₀.Normal ∧ U i.castSucc ≤ B₀ ∧ B₀ ≤ U i.succ ∧
        B_flag 0 = U i.castSucc ∧ B_flag (Fin.last r) = B₀ ∧
        (∀ j : Fin r, B_flag j.castSucc ≤ B_flag j.succ) ∧
        (∀ j : Fin (r + 1), ∀ h ∈ H, ∀ x ∈ B_flag j, h * x * h⁻¹ ∈ B_flag j) ∧
        (∀ j : Fin r, ∀ h ∈ H, ∀ x ∈ B_flag j.succ, ⁅x, h⁆ ∈ B_flag j.castSucc) ∧
        (∀ j : Fin r, b_gen j ∈ B_flag j.succ) ∧
        (∀ j : Fin r, ∀ x ∈ B_flag j.succ,
          ∃ u ∈ B_flag j.castSucc, ∃ n : ℤ, x = u * b_gen j ^ n) ∧
        (∀ m, U i.castSucc ≤ M m ∧ M m ≤ U i.succ) ∧
        (∀ m, ∀ h ∈ H, ∀ x ∈ M m, h * x * h⁻¹ ∈ M m) ∧
        (∀ u ∈ U i.succ, u ^ D ∈ B₀ ⊔ ⨆ m : Fin k, M m) ∧
        (∀ m : Fin k, ∀ y ∈ M m, ∃ z ∈ M m, ⁅(a m).val, z⁆ * (y ^ δ m)⁻¹ ∈ U i.castSucc) := by
    intro i
    have : (U i.castSucc).Normal := hU_norm i.castSucc
    have : (U i.succ).Normal := hU_norm i.succ
    have hUi_fg : Group.FG (U i.succ) := by
      have : Group.IsPolycyclic ((U i.succ).subgroupOf H) := Group.IsPolycyclic.subgroup _
      have hpoly : Group.IsPolycyclic (U i.succ) :=
        (Group.isPolycyclic_congr (Subgroup.subgroupOfEquivOfLe ((hU_le_F i.succ).trans hFH))).mp
          inferInstance
      exact Group.IsPolycyclic.fg
    have hF_cent : ∀ f ∈ F, ∀ u ∈ U i.succ, ⁅f, u⁆ ∈ U i.castSucc := by
      rintro f hf _ ⟨u, hu, rfl⟩
      have h1 : ⁅u, ⟨f, hf⟩⁆ ∈ Subgroup.upperCentralSeries F i.val :=
        Subgroup.mem_upperCentralSeries_succ_iff.mp hu ⟨f, hf⟩
      have h2 : ⁅(⟨f, hf⟩ : F), u⁆ ∈ Subgroup.upperCentralSeries F i.val := by
        have hrel : ⁅(⟨f, hf⟩ : F), u⁆ = ⁅u, ⟨f, hf⟩⁆⁻¹ := by
          simp [commutatorElement_def, mul_assoc]
        rw [hrel]; exact (Subgroup.upperCentralSeries F i.val).inv_mem h1
      exact ⟨⁅(⟨f, hf⟩ : F), u⁆, h2, rfl⟩
    have hU_tf : ∀ u ∈ U i.succ, ∀ n : ℕ, 0 < n → u ^ n ∈ U i.castSucc → u ∈ U i.castSucc := by
      rintro _ ⟨u, hu, rfl⟩ n hn ⟨v, hv, hvu⟩
      have huv : u ^ n = v := Subtype.ext (by simpa using hvu.symm)
      have hu_in : u ∈ Subgroup.upperCentralSeries F i.val :=
        upperCentralSeries_torsionFree_step hF_tf i.val u hu n hn (huv ▸ hv)
      exact ⟨u, hu_in, rfl⟩
    obtain ⟨r, D, δ, B₀, B_flag, b_gen, M, hD, hδ, hB₀n, hU0B, hBU1, hBf0, hBftop, hBfmono, _,
      hBfH, hBfcent, hbmem, hbcov, hMbound, hMH, hDpow, hδact⟩ :=
      exists_good_prime_layer H F (U i.castSucc) (U i.succ) (hU_le_F i.succ) (hU_mono i) hFH
        hcommH a ha_gen hUi_fg hF_cent hU_tf
    exact ⟨r, D, δ, B₀, B_flag, b_gen, M, hD, hδ, hB₀n, hU0B, hBU1, hBf0, hBftop, hBfmono,
      hBfH, hBfcent, hbmem, hbcov, hMbound, hMH, hDpow, hδact⟩
  choose r D δ B₀ B_flag b_gen M hD_pos hδ_pos hB₀_norm hU0B hBU1 hBf0 hBftop hBfmono
    hBfH hBfcent hbmem hbcov hMbound hMH hDpow hδact using hlayer
  -- Step 3: Define uniform length R and choose good prime p!
  let R_of : (n : ℕ) → n ≤ c → ℕ :=
    Nat.rec (fun _ ↦ k) (fun n prev hn ↦ r ⟨c - (n + 1), by omega⟩ + prev (by omega))
  let R : ℕ := R_of c le_rfl
  let Q_bad : ℕ := H.index * (∏ i : Fin c, D i * ∏ m : Fin k, δ i m)
  have hQ_pos : 0 < Q_bad := by
    refine Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero) ?_
    exact Finset.prod_pos fun i _ ↦ Nat.mul_pos (hD_pos i) (Finset.prod_pos fun m _ ↦ hδ_pos i m)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Q_bad + 1)
  have hpFact : Fact p.Prime := ⟨hp_prime⟩
  have hcop_of_dvd : ∀ q : ℕ, 0 < q → q ∣ Q_bad → p.Coprime q := fun q hq hdvd ↦ by
    have hq_le : q ≤ Q_bad := Nat.le_of_dvd hQ_pos hdvd
    exact (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr fun hpq ↦ by
      have : p ≤ q := Nat.le_of_dvd hq hpq
      omega
  have hp_cop_Hidx : p.Coprime H.index :=
    hcop_of_dvd H.index (Nat.pos_of_ne_zero Subgroup.index_ne_zero) (dvd_mul_right _ _)
  have hp_cop_D : ∀ i : Fin c, p.Coprime (D i) := fun i ↦
    hcop_of_dvd (D i) (hD_pos i) (dvd_trans (dvd_mul_right _ _)
      (dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin c ↦ D j * ∏ m : Fin k, δ j m)
        (Finset.mem_univ i)) (dvd_mul_left _ _)))
  have hp_cop_δ : ∀ i : Fin c, ∀ m : Fin k, p.Coprime (δ i m) := fun i m ↦
    hcop_of_dvd (δ i m) (hδ_pos i m) (dvd_trans (Finset.dvd_prod_of_mem (fun m' : Fin k ↦ δ i m')
      (Finset.mem_univ m))
      (dvd_trans (dvd_mul_left _ _)
        (dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin c ↦ D j * ∏ m' : Fin k, δ j m')
          (Finset.mem_univ i)) (dvd_mul_left _ _))))
  refine ⟨p, R, hpFact, ?_⟩
  -- Step 4: Fix any N ◁ G with N ≤ F and F / N a finite p-group!
  intro N hN_norm hNF hFN_fin hFN_p π
  let Gbar := G ⧸ N
  let Hbar : Subgroup Gbar := H.map π
  let Fbar : Subgroup Gbar := F.map π
  have hHbar_norm : Hbar.Normal := ‹H.Normal›.map π (QuotientGroup.mk'_surjective N)
  have hFbar_norm : Fbar.Normal := ‹F.Normal›.map π (QuotientGroup.mk'_surjective N)
  have hFbar_le_Hbar : Fbar ≤ Hbar := Subgroup.map_mono hFH
  -- Fbar ≃* F ⧸ N.subgroupOf F, so Fbar is a finite p-group!
  have hkerF : N.subgroupOf F = (π.comp F.subtype).ker := by
    ext x
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, MonoidHom.coe_comp,
      Function.comp_apply, Subgroup.coe_subtype, π, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  have hrangeF : (π.comp F.subtype).range = Fbar := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Function.comp_apply,
      Subgroup.coe_subtype, Fbar, Subgroup.mem_map, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  let eFbar : (F ⧸ N.subgroupOf F) ≃* Fbar :=
    (QuotientGroup.quotientMulEquivOfEq hkerF).trans
      ((QuotientGroup.quotientKerEquivRange (π.comp F.subtype)).trans
        (MulEquiv.subgroupCongr hrangeF))
  have hFbar_fin : Finite Fbar := Finite.of_equiv _ eFbar.toEquiv
  have hFbar_p : IsPGroup p Fbar := isPGroup_of_mulEquiv eFbar hFN_p
  -- Helper: Hbar ⧸ Fbar.subgroupOf Hbar ≃* H ⧸ F.subgroupOf H!
  let φ_HF : H →* Hbar ⧸ Fbar.subgroupOf Hbar :=
    (QuotientGroup.mk' (Fbar.subgroupOf Hbar)).comp (π.subgroupMap H)
  have hφ_HF_ker : φ_HF.ker = F.subgroupOf H := by
    ext ⟨h, hh⟩
    change QuotientGroup.mk (⟨π h, ⟨h, hh, rfl⟩⟩ : Hbar) = 1 ↔ h ∈ F
    rw [QuotientGroup.eq_one_iff]
    change π h ∈ Fbar ↔ h ∈ F
    simp only [Fbar, Subgroup.mem_map]
    constructor
    · rintro ⟨f, hf, hfh⟩
      have hdiff : f⁻¹ * h ∈ N := QuotientGroup.eq.mp hfh
      have : h = f * (f⁻¹ * h) := by group
      rw [this]; exact F.mul_mem hf (hNF hdiff)
    · intro hf; exact ⟨h, hf, rfl⟩
  have hφ_HF_surj : Function.Surjective φ_HF :=
    (QuotientGroup.mk'_surjective _).comp (π.subgroupMap_surjective H)
  let eHF : (H ⧸ F.subgroupOf H) ≃* (Hbar ⧸ Fbar.subgroupOf Hbar) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_HF_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ_HF hφ_HF_surj)
  have hcomm_Hbar : commutator Hbar ≤ Fbar.subgroupOf Hbar := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨⟨_, ⟨h₁, hh₁, rfl⟩⟩, ⟨_, ⟨h₂, hh₂, rfl⟩⟩, rfl⟩
    change ⁅π h₁, π h₂⁆ ∈ Fbar
    rw [← map_commutatorElement]
    have h1 : ⁅(⟨h₁, hh₁⟩ : H), ⟨h₂, hh₂⟩⁆ ∈ F.subgroupOf H :=
      hcommH (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    exact ⟨⁅h₁, h₂⁆, h1, rfl⟩
  -- Images of U, B₀, M in Gbar!
  let Ubar : Fin (c + 1) → Subgroup Gbar := fun i ↦ (U i).map π
  let B₀bar : Fin c → Subgroup Gbar := fun i ↦ (B₀ i).map π
  let Mbar : Fin c → Fin k → Subgroup Gbar := fun i m ↦ (M i m).map π
  have hUbar_norm : ∀ i, (Ubar i).Normal := fun i ↦
    (hU_norm i).map π (QuotientGroup.mk'_surjective N)
  have hB₀bar_norm : ∀ i, (B₀bar i).Normal := fun i ↦
    (hB₀_norm i).map π (QuotientGroup.mk'_surjective N)
  have hUbar_bot : Ubar 0 = ⊥ := by simp [Ubar, hU_bot]
  have hUbar_top : Ubar (Fin.last c) = Fbar := by simp [Ubar, hU_top, Fbar]
  have hUbar_le_Fbar : ∀ i, Ubar i ≤ Fbar := fun i ↦ Subgroup.map_mono (hU_le_F i)
  have hUbar_mono : ∀ i : Fin c, Ubar i.castSucc ≤ Ubar i.succ := fun i ↦
    Subgroup.map_mono (hU_mono i)
  have hU0Bbar : ∀ i : Fin c, Ubar i.castSucc ≤ B₀bar i := fun i ↦ Subgroup.map_mono (hU0B i)
  have hBU1bar : ∀ i : Fin c, B₀bar i ≤ Ubar i.succ := fun i ↦ Subgroup.map_mono (hBU1 i)
  have hFbar_cent_Ubar : ∀ i : Fin c, ∀ f ∈ Fbar, ∀ u ∈ Ubar i.succ, ⁅f, u⁆ ∈ Ubar i.castSucc := by
    rintro i _ ⟨f, hf, rfl⟩ _ ⟨u, ⟨u', hu', rfl⟩, rfl⟩
    rw [← map_commutatorElement]
    have h1 : ⁅u', ⟨f, hf⟩⁆ ∈ Subgroup.upperCentralSeries F i.val :=
      Subgroup.mem_upperCentralSeries_succ_iff.mp hu' ⟨f, hf⟩
    have h2 : ⁅(⟨f, hf⟩ : F), u'⁆ ∈ Subgroup.upperCentralSeries F i.val := by
      have hrel : ⁅(⟨f, hf⟩ : F), u'⁆ = ⁅u', ⟨f, hf⟩⁆⁻¹ := by
        simp [commutatorElement_def, mul_assoc]
      rw [hrel]; exact (Subgroup.upperCentralSeries F i.val).inv_mem h1
    exact ⟨⁅f, u'.val⁆, ⟨⁅(⟨f, hf⟩ : F), u'⁆, h2, rfl⟩, rfl⟩
  -- Key p-group surjectivity consequences at every layer i : Fin c!
  have hUbar_decomp : ∀ i : Fin c, Ubar i.succ = B₀bar i ⊔ ⨆ m : Fin k, Mbar i m := by
    intro i
    refine le_antisymm ?_ (sup_le (hBU1bar i) (iSup_le fun m ↦ Subgroup.map_mono (hMbound i m).2))
    intro x hx
    have hUfin : Finite (Ubar i.succ) :=
      Finite.of_injective (Subgroup.inclusion (hUbar_le_Fbar i.succ))
        (Subgroup.inclusion_injective _)
    have hUp : IsPGroup p (Ubar i.succ) := fun z ↦ by
      obtain ⟨n, hn⟩ := hFbar_p ⟨z.val, hUbar_le_Fbar i.succ z.property⟩
      exact ⟨n, Subtype.ext (by simpa using congrArg Subtype.val hn)⟩
    obtain ⟨⟨z, hzU⟩, hzpow⟩ := isPGroup_surj_pow hUp (hp_cop_D i) ⟨x, hx⟩
    have hzx : z ^ D i = x := congrArg Subtype.val hzpow
    obtain ⟨u, huU, rfl⟩ := hzU
    rw [← hzx, ← map_pow]
    have hmem := hDpow i u huU
    have hmap_sup : (B₀ i ⊔ ⨆ m : Fin k, M i m).map π = B₀bar i ⊔ ⨆ m : Fin k, Mbar i m := by
      rw [Subgroup.map_sup, Subgroup.map_iSup]
    rw [← hmap_sup]
    exact ⟨u ^ D i, hmem, rfl⟩
  have hMbar_surj : ∀ (i : Fin c) (m : Fin k) (y : Gbar), y ∈ Mbar i m →
      ∃ z ∈ Mbar i m, ⁅π (a m).val, z⁆ * y⁻¹ ∈ Ubar i.castSucc := by
    intro i m y hy
    have hMleF : Mbar i m ≤ Fbar := (Subgroup.map_mono (hMbound i m).2).trans (hUbar_le_Fbar i.succ)
    have hMfin : Finite (Mbar i m) :=
      Finite.of_injective (Subgroup.inclusion hMleF) (Subgroup.inclusion_injective _)
    have hMp : IsPGroup p (Mbar i m) := fun z ↦ by
      obtain ⟨n, hn⟩ := hFbar_p ⟨z.val, hMleF z.property⟩
      exact ⟨n, Subtype.ext (by simpa using congrArg Subtype.val hn)⟩
    obtain ⟨⟨w, hwM⟩, hwpow⟩ := isPGroup_surj_pow hMp (hp_cop_δ i m) ⟨y, hy⟩
    have hwy : w ^ δ i m = y := congrArg Subtype.val hwpow
    obtain ⟨y₀, hy₀M, rfl⟩ := hwM
    obtain ⟨z₀, hz₀M, hact⟩ := hδact i m y₀ hy₀M
    refine ⟨π z₀, ⟨z₀, hz₀M, rfl⟩, ?_⟩
    rw [← hwy, ← map_pow, ← map_inv, ← map_commutatorElement, ← map_mul]
    exact ⟨⁅(a m).val, z₀⁆ * (y₀ ^ δ i m)⁻¹, hact, rfl⟩
  -- Step 5: Descending induction on n = 0, ..., c constructing C_n ≤ Hbar with Ubar (c - n) ≤ C_n!
  have hdesc : ∀ (n : ℕ) (hn : n ≤ c),
      let idx : Fin (c + 1) := ⟨c - n, by omega⟩
      ∃ C : Subgroup Gbar,
        Ubar idx ≤ C ∧ C ≤ Hbar ∧
        C ⊔ Fbar = Hbar ∧
        Nonempty (CentralCyclicSeries (C ⧸ (Ubar idx).subgroupOf C) (R_of n hn)) ∧
        (∀ g : Gbar, ∃ f ∈ Fbar,
          C.map (MulAut.conj g).toMonoidHom = C.map (MulAut.conj f).toMonoidHom) ∧
        (∀ h ∈ Hbar, C.map (MulAut.conj h).toMonoidHom = C → h ∈ C) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hidx : (⟨c - 0, by omega⟩ : Fin (c + 1)) = Fin.last c := by ext; simp
      have hUeq : Ubar ⟨c - 0, by omega⟩ = Fbar := hidx ▸ hUbar_top
      refine ⟨Hbar, hUeq ▸ hFbar_le_Hbar, le_rfl, sup_of_le_left hFbar_le_Hbar, ?_, ?_, ?_⟩
      · have hsub_eq : Fbar.subgroupOf Hbar = (Ubar ⟨c - 0, by omega⟩).subgroupOf Hbar := by
          rw [hUeq]
        exact ⟨centralCyclicSeries_of_mulEquiv
          (eHF.trans (QuotientGroup.quotientMulEquivOfEq hsub_eq)) S_HF⟩
      · intro g
        refine ⟨1, Fbar.one_mem, ?_⟩
        ext x
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one,
          mul_one, exists_eq_right]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact hHbar_norm.conj_mem a ha g
        · intro hx; exact ⟨g⁻¹ * x * g, by simpa using hHbar_norm.conj_mem x hx g⁻¹, by group⟩
      · intro h hh _; exact hh
    | succ n ih =>
      intro hn
      obtain ⟨C_hi, hU_le_Chi, hChi_le_H, hChi_sup_F, ⟨S_hi⟩, hChi_conj, hChi_self⟩ :=
        ih (by omega)
      let i : Fin c := ⟨c - (n + 1), by omega⟩
      have hi_succ : i.succ = ⟨c - n, by omega⟩ := by ext; simp [i]; omega
      have hUhi_le_Chi : Ubar i.succ ≤ C_hi := hi_succ ▸ hU_le_Chi
      have hUhi_norm : (Ubar i.succ).Normal := hUbar_norm i.succ
      have hUlo_norm : (Ubar i.castSucc).Normal := hUbar_norm i.castSucc
      have hB₀_norm_i : (B₀bar i).Normal := hB₀bar_norm i
      have hS_hi' :
          CentralCyclicSeries (C_hi ⧸ (Ubar i.succ).subgroupOf C_hi) (R_of n (by omega)) :=
        centralCyclicSeries_of_mulEquiv
          (QuotientGroup.quotientMulEquivOfEq (by rw [hi_succ])) S_hi
      have hChi_nil : Group.IsNilpotent (C_hi ⧸ (Ubar i.succ).subgroupOf C_hi) :=
        (fg_and_isNilpotent_of_centralCyclicSeries hS_hi').2
      have hMbar_Hinv : ∀ (m : Fin k), ∀ h ∈ Hbar, ∀ x ∈ Mbar i m, h * x * h⁻¹ ∈ Mbar i m := by
        rintro m _ ⟨h₀, hh₀, rfl⟩ _ ⟨u₀, hu₀, rfl⟩
        rw [← map_inv, ← map_mul, ← map_mul]
        exact ⟨h₀ * u₀ * h₀⁻¹, hMH i m h₀ hh₀ u₀ hu₀, rfl⟩
      obtain ⟨C_lo, hB₀_le_Clo, hClo_le_Chi, hClo_sup_Uhi, hClo_inf_Uhi, hClo_sup_F, hClo_conj,
          hClo_self⟩ :=
        descent_step_split Hbar Fbar (Ubar i.castSucc) (B₀bar i) (Ubar i.succ) C_hi
          hFbar_le_Hbar (hUbar_le_Fbar i.succ) (hU0Bbar i) (hBU1bar i) hUhi_le_Chi hChi_le_H
          hChi_sup_F hFbar_fin hcomm_Hbar (hFbar_cent_Ubar i) (Mbar i) (fun m ↦ π (a m).val)
          (fun m ↦ ⟨(a m).val, (a m).property, rfl⟩) (fun m ↦ Subgroup.map_mono (hMbound i m).2)
          hMbar_Hinv (hUbar_decomp i) (hMbar_surj i) hChi_nil hChi_conj hChi_self
      have hBfH_bar : ∀ j : Fin (r i + 1), ∀ h ∈ Hbar, ∀ x ∈ (B_flag i j).map π,
          h * x * h⁻¹ ∈ (B_flag i j).map π := by
        rintro j _ ⟨h₀, hh₀, rfl⟩ _ ⟨x₀, hx₀, rfl⟩
        rw [← map_inv, ← map_mul, ← map_mul]
        exact ⟨h₀ * x₀ * h₀⁻¹, hBfH i j h₀ hh₀ x₀ hx₀, rfl⟩
      have hBfcent_bar : ∀ j : Fin (r i), ∀ h ∈ Hbar, ∀ x ∈ (B_flag i j.succ).map π,
          ⁅x, h⁆ ∈ (B_flag i j.castSucc).map π := by
        rintro j _ ⟨h₀, hh₀, rfl⟩ _ ⟨x₀, hx₀, rfl⟩
        rw [← map_commutatorElement]
        exact ⟨⁅x₀, h₀⁆, hBfcent i j h₀ hh₀ x₀ hx₀, rfl⟩
      have hbcov_bar : ∀ j : Fin (r i), ∀ x ∈ (B_flag i j.succ).map π,
          ∃ u ∈ (B_flag i j.castSucc).map π, ∃ m : ℤ, x = u * (π (b_gen i j)) ^ m := by
        rintro j _ ⟨x₀, hx₀, rfl⟩
        obtain ⟨u₀, hu₀, m, rfl⟩ := hbcov i j x₀ hx₀
        exact ⟨π u₀, ⟨u₀, hu₀, rfl⟩, m, by rw [map_mul, map_zpow]⟩
      have hS_lo : Nonempty (CentralCyclicSeries
          (C_lo ⧸ (Ubar i.castSucc).subgroupOf C_lo) (r i + R_of n (by omega))) :=
        descent_step_series Hbar (Ubar i.castSucc) (B₀bar i) (Ubar i.succ) C_hi C_lo
          (hU0Bbar i) (hBU1bar i) hB₀_le_Clo hClo_le_Chi hChi_le_H hClo_sup_Uhi hClo_inf_Uhi
          (fun j ↦ (B_flag i j).map π) (fun j ↦ π (b_gen i j))
          (by simp [Ubar, hBf0 i]) (by simp [B₀bar, hBftop i])
          (fun j ↦ Subgroup.map_mono (hBfmono i j)) hBfH_bar hBfcent_bar
          (fun j ↦ ⟨b_gen i j, hbmem i j, rfl⟩) hbcov_bar hS_hi'
      exact ⟨C_lo, (hU0Bbar i).trans hB₀_le_Clo, hClo_le_Chi.trans hChi_le_H, hClo_sup_F, hS_lo,
        hClo_conj, hClo_self⟩
  -- Step 6: Extract Cbar := C_c (at idx = 0, Ubar 0 = ⊥) and Dbar := N_{Gbar}(Cbar)!
  obtain ⟨Cbar, _, hCbar_le_Hbar, hCbar_sup_Fbar, ⟨S_Cbar_q⟩, hCbar_conj, hCbar_self⟩ :=
    hdesc c le_rfl
  have hU0_eq : (⟨c - c, by omega⟩ : Fin (c + 1)) = 0 := by ext; simp
  have hS_Cbar : CentralCyclicSeries Cbar R := by
    have hbot : (Ubar ⟨c - c, by omega⟩).subgroupOf Cbar = ⊥ := by
      rw [hU0_eq, hUbar_bot]
      ext x; simp
    exact centralCyclicSeries_of_quotient_bot
      (centralCyclicSeries_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hbot) S_Cbar_q)
  let Dbar : Subgroup Gbar := Subgroup.normalizer (Cbar : Set Gbar)
  have hCbar_le_Dbar : Cbar ≤ Dbar := Subgroup.le_normalizer
  have hDbar_sup_Fbar : Dbar ⊔ Fbar = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    obtain ⟨f, hfF, hconj⟩ := hCbar_conj g
    have hfg : f⁻¹ * g ∈ Dbar := by
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have hconj_eq : Cbar.map (MulAut.conj (f⁻¹ * g)).toMonoidHom = Cbar := by
        have hcomp : (MulAut.conj (f⁻¹ * g)).toMonoidHom =
            (MulAut.conj f⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom :=
          MonoidHom.ext fun y ↦ by simp [MulAut.conj_apply, mul_assoc]
        rw [hcomp, ← Subgroup.map_map, hconj, Subgroup.map_map]
        have hid : (MulAut.conj f⁻¹).toMonoidHom.comp (MulAut.conj f).toMonoidHom =
            MonoidHom.id Gbar :=
          MonoidHom.ext fun y ↦ by simp only [MonoidHom.coe_comp, Function.comp_apply,
            MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.id_apply]; group
        rw [hid, Subgroup.map_id]
      constructor
      · intro hx; rw [← hconj_eq]; exact ⟨x, hx, rfl⟩
      · intro hx
        rw [← hconj_eq] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
        have : x = y := mul_left_cancel (mul_right_cancel hyx.symm)
        exact this ▸ hy
    have hg : g = f * (f⁻¹ * g) := by group
    rw [hg]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hfF) (Subgroup.mem_sup_left hfg)
  have hCbar_eq_inf : Cbar = Dbar ⊓ Hbar := by
    refine le_antisymm (le_inf hCbar_le_Dbar hCbar_le_Hbar) ?_
    rintro h ⟨hhD, hhH⟩
    have hnorm : Cbar.map (MulAut.conj h).toMonoidHom = Cbar := by
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (Subgroup.mem_normalizer_iff.mp hhD a).mp ha
      · intro hx
        have h1 : h⁻¹ * x * h ∈ Cbar := by
          have := (Subgroup.mem_normalizer_iff.mp (Dbar.inv_mem hhD) x).mp hx
          simpa using this
        exact ⟨h⁻¹ * x * h, h1, by group⟩
    exact hCbar_self h hhH hnorm
  -- Index [Dbar : Cbar] divides [G : H], hence is finite and coprime to p!
  let ψ_idx : Dbar →* Gbar ⧸ Hbar := (QuotientGroup.mk' Hbar).comp Dbar.subtype
  have hψ_idx_ker : ψ_idx.ker = Cbar.subgroupOf Dbar := by
    ext d
    simp only [MonoidHom.mem_ker, ψ_idx, MonoidHom.coe_comp, Function.comp_apply,
      Subgroup.coe_subtype, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    constructor
    · intro hdH; exact hCbar_eq_inf.symm ▸ ⟨d.property, hdH⟩
    · intro hdC; exact hCbar_le_Hbar hdC
  have hGbar_Hbar_card : Nat.card (Gbar ⧸ Hbar) = H.index := by
    let φ_GH : G →* Gbar ⧸ Hbar := (QuotientGroup.mk' Hbar).comp π
    have hker : φ_GH.ker = H := by
      ext g
      simp only [MonoidHom.mem_ker, φ_GH, MonoidHom.coe_comp, Function.comp_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Hbar, Subgroup.mem_map]
      constructor
      · rintro ⟨h, hh, hhg⟩
        have hdiff : h⁻¹ * g ∈ N := QuotientGroup.eq.mp hhg
        have : g = h * (h⁻¹ * g) := by group
        rw [this]; exact H.mul_mem hh (hFH (hNF hdiff))
      · intro hg; exact ⟨g, hg, rfl⟩
    let eGH : (G ⧸ H) ≃* (Gbar ⧸ Hbar) :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ_GH
          ((QuotientGroup.mk'_surjective Hbar).comp (QuotientGroup.mk'_surjective N)))
    rw [← Nat.card_congr eGH.toEquiv, Subgroup.index_eq_card]
  have hGbar_Hbar_fin : Finite (Gbar ⧸ Hbar) :=
    Nat.finite_of_card_ne_zero (hGbar_Hbar_card ▸ Subgroup.index_ne_zero)
  have hidx_dvd : (Cbar.subgroupOf Dbar).index ∣ H.index := by
    rw [Subgroup.index_eq_card, ← hGbar_Hbar_card]
    let eQ : (Dbar ⧸ Cbar.subgroupOf Dbar) ≃* ψ_idx.range :=
      (QuotientGroup.quotientMulEquivOfEq hψ_idx_ker.symm).trans
        (QuotientGroup.quotientKerEquivRange ψ_idx)
    rw [Nat.card_congr eQ.toEquiv]
    exact Subgroup.card_subgroup_dvd_card ψ_idx.range
  have hCbar_fi : (Cbar.subgroupOf Dbar).FiniteIndex :=
    ⟨fun h0 ↦ Subgroup.index_ne_zero (Nat.eq_zero_of_zero_dvd (h0 ▸ hidx_dvd))⟩
  have hCbar_cop : p.Coprime (Cbar.subgroupOf Dbar).index :=
    hp_cop_Hidx.coprime_dvd_right hidx_dvd
  -- HasNoPPrimeTorsion p Cbar!
  have hCbar_no_p' : HasNoPPrimeTorsion p Cbar := by
    intro x m hm hcop hxm
    have hxF : x.val ∈ Fbar := by
      let q : Hbar ⧸ Fbar.subgroupOf Hbar := QuotientGroup.mk ⟨x.val, hCbar_le_Hbar x.property⟩
      have hqm : q ^ m = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        have : (⟨x.val, hCbar_le_Hbar x.property⟩ : Hbar) ^ m = 1 :=
          Subtype.ext (by simpa using congrArg Subtype.val hxm)
        rw [this]; exact (Fbar.subgroupOf Hbar).one_mem
      have hqm' : (eHF.symm q) ^ m = 1 := by rw [← map_pow, hqm, map_one]
      have hq1' : eHF.symm q = 1 := hHF_tf (eHF.symm q) m hm hqm'
      have hq1 : q = 1 := by
        have := congrArg eHF hq1'; simpa using this
      exact (QuotientGroup.eq_one_iff (⟨x.val, hCbar_le_Hbar x.property⟩ : Hbar)).mp hq1
    obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hFbar_p
    have hdvd1 : orderOf (⟨x.val, hxF⟩ : Fbar) ∣ p ^ e := he ▸ orderOf_dvd_natCard _
    have hdvd2 : orderOf (⟨x.val, hxF⟩ : Fbar) ∣ m :=
      orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using congrArg Subtype.val hxm))
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp_prime).mp hdvd1
    have ht0 : t = 0 := by
      by_contra htne
      have hpm : p ∣ m := dvd_trans (dvd_pow_self p htne) (ht ▸ hdvd2)
      exact hp_prime.not_dvd_one ((Nat.Prime.coprime_iff_not_dvd hp_prime).mp hcop hpm |>.elim)
    have hord1 : orderOf (⟨x.val, hxF⟩ : Fbar) = 1 := by rw [ht, ht0, pow_zero]
    exact Subtype.ext (by simpa using congrArg Subtype.val (orderOf_eq_one_iff.mp hord1))
  exact ⟨Dbar, Cbar, hDbar_sup_Fbar, hCbar_eq_inf, hCbar_fi, hCbar_cop, hCbar_no_p', ⟨hS_Cbar⟩⟩

end PaperLib
