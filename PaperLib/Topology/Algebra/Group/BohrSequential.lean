module

public import PaperLib.Topology.Algebra.Group.BohrTopology
public import PaperLib.Topology.Cardinal.Tightness

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Sequential Discreteness of the Bohr Topology and Character Condensation

For an abelian group $G$, the Bohr topology $G^\sharp$ (`Bohr G`) is precompact, Hausdorff, and
non-discrete whenever $G$ is infinite (`Bohr.discreteTopology_iff_finite`), yet its convergent
sequences coincide with those of the discrete topology:

1. **Flor's theorem (1967)**: via a nested-interval lacunary circle character construction and a
   coherent quantitative cyclic character extension tower, every sequence converging to $0$ in
   `Bohr G` is eventually zero (`Bohr.eventually_eq_zero_of_tendsto_zero`), sequential convergence
   is eventual constancy (`Bohr.tendsto_iff_eventually_eq`, `Bohr.eventually_eq_of_tendsto`),
   convergent sequences have finite range (`Bohr.finite_range_of_tendsto`), and `Bohr G` is
   first-countable (or metrizable) iff $G$ is finite (`Bohr.firstCountableTopology_iff_finite`).
2. **Homogeneous character & $\aleph_0$ criterion**: `pointCharacter` and `spaceCharacter` are
   homeomorphism-invariant and translation-homogeneous (`TopologicalGroup.pointCharacter_eq_one`,
   `TopologicalGroup.spaceCharacter_eq_pointCharacter_one`), with `FirstCountableTopology X ↔
   spaceCharacter X ≤ ℵ₀` (`TopologicalSpace.firstCountableTopology_iff_spaceCharacter_le_aleph0`).
3. **Arhangel'skiĭ's condensation**: every identity neighborhood in a commutative group belongs to
   a coarser first-countable group topology (`GroupTopology.exists_firstCountable_ge_mem_nhds`), so
   every Hausdorff group topology on an infinite commutative group $G$ condenses onto one of
   character $\le \#G$ (`GroupTopology.exists_t2_ge_spaceCharacter_le_mk`).
4. **Witnesses**: `Bohr ℤ`, `Bohr (ZMod 2)`, `Bohr.not_tendsto_natCast_int`, and
   `AddGroupTopology.exists_t2_firstCountable_gt_bohr_int`.

## Main declarations
* `Bohr.eventually_eq_zero_of_tendsto_zero`, `Bohr.tendsto_iff_eventually_eq`,
  `Bohr.finite_range_of_tendsto`, `Bohr.firstCountableTopology_iff_finite`.
* `TopologicalGroup.pointCharacter_eq_one`, `TopologicalGroup.spaceCharacter_eq_pointCharacter_one`,
  `TopologicalSpace.firstCountableTopology_iff_spaceCharacter_le_aleph0`.
* `GroupTopology.exists_firstCountable_ge_mem_nhds`,
  `GroupTopology.exists_t2_ge_spaceCharacter_le_mk` (and `AddGroupTopology` duals).

## References

* Dekui Peng, *On The Lattice of Group Topologies*, arXiv:2310.08269 (2023) (source licensed
  under CC BY 4.0).
-/
@[expose] public section
noncomputable section
open Cardinal Filter Function Set Topology
open scoped DirectSum NNReal Pointwise Uniformity

/-! ### Quantitative Circle Characters and Flor's Theorem on `Bohr G` -/

namespace Bohr

section LacunaryAndExtension

private lemma norm_unitAddCircle_ge_quarter_of_mem_Icc {x : ℝ} (hx₁ : 1 / 4 ≤ x)
    (hx₂ : x ≤ 3 / 4) : 1 / 4 ≤ ‖(x : UnitAddCircle)‖ := by
  by_cases hhalf : x ≤ 1 / 2
  · have habs : |x| ≤ |(1 : ℝ)| / 2 := by rw [abs_of_nonneg (by linarith), abs_one]; exact hhalf
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs, abs_of_nonneg (by linarith)]
    exact hx₁
  · push Not at hhalf; let t : ℝ := x - 1
    have hcoe : (x : UnitAddCircle) = (t : UnitAddCircle) := by
      rw [show x = t + 1 by ring, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    have habs : |t| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_of_nonpos (by dsimp [t]; linarith), abs_one]; dsimp [t]; linarith
    rw [hcoe, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs,
      abs_of_nonpos (by dsimp [t]; linarith)]; dsimp [t]; linarith

/-- **Lacunary nested-interval circle character lemma**: if `m : ℕ → ℤ` has unbounded absolute
values at infinity (`∀ N B : ℕ, ∃ n ≥ N, B ≤ (m n).natAbs`), then there exist `α : ℝ` and a
strictly increasing `s : ℕ → ℕ` with `1 / 4 ≤ ‖(((m (s k) : ℝ) * α : ℝ) : UnitAddCircle)‖` for
all `k : ℕ`. -/
theorem exists_real_strictMono_norm_unitAddCircle_ge {m : ℕ → ℤ}
    (hm : ∀ N B : ℕ, ∃ n ≥ N, B ≤ (m n).natAbs) :
    ∃ (α : ℝ) (s : ℕ → ℕ), StrictMono s ∧
      ∀ k : ℕ, 1 / 4 ≤ ‖(((m (s k) : ℝ) * α : ℝ) : UnitAddCircle)‖ := by
  let step : ℕ → ℕ → ℕ
    | 0, _ => (hm 0 1).choose
    | _ + 1, prev => (hm (prev + 1) (4 * (m prev).natAbs)).choose
  let s : ℕ → ℕ := fun k ↦ Nat.rec (step 0 0) (fun j acc ↦ step (j + 1) acc) k
  have hs_succ : ∀ k : ℕ, s k + 1 ≤ s (k + 1) ∧ 4 * (m (s k)).natAbs ≤ (m (s (k + 1))).natAbs :=
    fun k ↦ (hm (s k + 1) (4 * (m (s k)).natAbs)).choose_spec
  let a : ℕ → ℕ := fun k ↦ (m (s k)).natAbs
  have ha_pos : ∀ k : ℕ, 1 ≤ a k := fun k ↦ by
    induction k with
    | zero => exact (hm 0 1).choose_spec.2
    | succ k _ => have h4 : 4 * a k ≤ a (k + 1) := (hs_succ k).2; omega
  have ha_real_pos : ∀ k : ℕ, (0 : ℝ) < (a k : ℝ) := fun k ↦
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (ha_pos k))
  let M : ℕ → ℤ := fun k ↦ Nat.rec (0 : ℤ)
    (fun j Mj ↦ Int.ceil ((a (j + 1) : ℝ) * (((Int.cast Mj : ℝ) + 1 / 4) / (a j : ℝ)))) k
  let u : ℕ → ℝ := fun k ↦ ((Int.cast (M k) : ℝ) + 1 / 4) / (a k : ℝ)
  let v : ℕ → ℝ := fun k ↦ ((Int.cast (M k) : ℝ) + 3 / 4) / (a k : ℝ)
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun k ↦ by
    have hceil : (a (k + 1) : ℝ) * u k ≤ (Int.cast (M (k + 1)) : ℝ) := Int.le_ceil _
    rw [le_div_iff₀ (ha_real_pos (k + 1)), mul_comm]; linarith
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦ by
    have hceil : (Int.cast (M (k + 1)) : ℝ) < (a (k + 1) : ℝ) * u k + 1 := Int.ceil_lt_add_one _
    have hpos_k := ha_real_pos k
    have hgrow_r : 4 * (a k : ℝ) ≤ (a (k + 1) : ℝ) := by exact_mod_cast (hs_succ k).2
    have hdiff : v k - u k = 1 / (2 * (a k : ℝ)) := by dsimp [u, v]; field_simp [hpos_k.ne']; ring
    have hgap : 2 ≤ (a (k + 1) : ℝ) * (v k - u k) := by
      rw [hdiff, mul_one_div, le_div_iff₀ (by positivity)]; linarith
    rw [div_le_iff₀ (ha_real_pos (k + 1)), mul_comm (v k)]; linarith
  have huv : ∀ k : ℕ, u k ≤ v k := fun k ↦
    div_le_div_of_nonneg_right (by linarith) (ha_real_pos k).le
  have huv_all : ∀ j k : ℕ, u j ≤ v k := fun j k ↦
    (le_total j k).elim (fun h ↦ (hu_mono h).trans (huv k)) fun h ↦ (huv j).trans (hv_anti h)
  have hbdd : BddAbove (Set.range u) := ⟨v 0, by rintro _ ⟨j, rfl⟩; exact huv_all j 0⟩
  let α : ℝ := sSup (Set.range u)
  refine ⟨α, s, strictMono_nat_of_lt_succ fun k ↦ (hs_succ k).1, fun k ↦ ?_⟩
  have hpos_k := ha_real_pos k
  have hmul_low : (Int.cast (M k) : ℝ) + 1 / 4 ≤ (a k : ℝ) * α := by
    have h := (div_le_iff₀ hpos_k).mp (le_csSup hbdd ⟨k, rfl⟩); linarith
  have hmul_high : (a k : ℝ) * α ≤ (Int.cast (M k) : ℝ) + 3 / 4 := by
    have h := (le_div_iff₀ hpos_k).mp
      (csSup_le (Set.range_nonempty u) <| by rintro _ ⟨j, rfl⟩; exact huv_all j k); linarith
  let x : ℝ := (a k : ℝ) * α - (Int.cast (M k) : ℝ)
  have hx_coe : (((a k : ℝ) * α : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [show (a k : ℝ) * α = x + (M k) • (1 : ℝ) by dsimp [x]; simp [zsmul_eq_mul],
      AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have hnorm_abs : ‖(((m (s k) : ℝ) * α : ℝ) : UnitAddCircle)‖ =
      ‖(((a k : ℝ) * α : ℝ) : UnitAddCircle)‖ := by
    rcases Int.natAbs_eq (m (s k)) with hpos | hneg
    · have hpos' : m (s k) = Int.ofNat (a k) := hpos
      rw [show (m (s k) : ℝ) = (a k : ℝ) by exact_mod_cast hpos']
    · have hneg' : m (s k) = -Int.ofNat (a k) := hneg
      rw [show (m (s k) : ℝ) = -(a k : ℝ) by exact_mod_cast hneg', neg_mul,
        AddCircle.coe_neg, norm_neg]
  rw [hnorm_abs, hx_coe]
  exact norm_unitAddCircle_ge_quarter_of_mem_Icc (by dsimp [x]; linarith) (by dsimp [x]; linarith)

private lemma exists_hom_sup_zmultiples_of_compat {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (χ : H →+ UnitAddCircle) (y : G) (w : UnitAddCircle)
    (hw : ∀ (k : ℤ) (hk : k • y ∈ H), χ ⟨k • y, hk⟩ = k • w) :
    ∃ χ' : ↥(H ⊔ AddSubgroup.zmultiples y) →+ UnitAddCircle,
      (∀ h : H, χ' ⟨h.val, AddSubgroup.mem_sup_left h.property⟩ = χ h) ∧
        χ' ⟨y, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y)⟩ = w := by
  let Φ : (H × ℤ) →+ G :=
    { toFun := fun p ↦ (p.1 : G) + p.2 • y, map_zero' := by simp
      map_add' := fun p q ↦ by dsimp; rw [add_zsmul]; abel }
  let Ψ : (H × ℤ) →+ UnitAddCircle :=
    { toFun := fun p ↦ χ p.1 + p.2 • w, map_zero' := by simp
      map_add' := fun p q ↦ by dsimp; rw [map_add, add_zsmul]; abel }
  have hker : ∀ p ∈ Φ.ker, Ψ p = 0 := by
    rintro ⟨h, k⟩ hp; have hky : k • y = (-h : G) := eq_neg_of_add_eq_zero_right hp
    have hmem : k • y ∈ H := hky ▸ (-h).property; have hval := hw k hmem
    rw [show (⟨k • y, hmem⟩ : H) = -h from Subtype.ext hky, map_neg] at hval
    change χ h + k • w = 0; rw [← hval, add_neg_cancel]
  have hrange : Φ.range = H ⊔ AddSubgroup.zmultiples y := by
    ext x; simp only [AddMonoidHom.mem_range, Prod.exists, AddSubgroup.mem_sup,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨h, k, hk⟩ ↦ ⟨h.val, h.property, k • y, ⟨k, rfl⟩, hk⟩,
      fun ⟨h, hh, _, ⟨k, rfl⟩, hk⟩ ↦ ⟨⟨h, hh⟩, k, hk⟩⟩
  let eRange : ↥(H ⊔ AddSubgroup.zmultiples y) →+ ↥Φ.range :=
    { toFun := fun x ↦ ⟨x.val, hrange.symm ▸ x.property⟩, map_zero' := rfl, map_add' :=
        fun _ _ ↦ rfl }
  let χ' : ↥(H ⊔ AddSubgroup.zmultiples y) →+ UnitAddCircle :=
    (QuotientAddGroup.lift Φ.ker Ψ hker).comp
      ((QuotientAddGroup.quotientKerEquivRange Φ).symm.toAddMonoidHom.comp eRange)
  have happly : ∀ (h : H) (k : ℤ) (hx : (h : G) + k • y ∈ H ⊔ AddSubgroup.zmultiples y),
      χ' ⟨(h : G) + k • y, hx⟩ = χ h + k • w := fun h k hx ↦ by
    have he : eRange ⟨(h : G) + k • y, hx⟩ =
        (QuotientAddGroup.quotientKerEquivRange Φ) (QuotientAddGroup.mk (h, k)) := Subtype.ext rfl
    change QuotientAddGroup.lift Φ.ker Ψ hker
      ((QuotientAddGroup.quotientKerEquivRange Φ).symm (eRange ⟨(h : G) + k • y, hx⟩)) = _
    rw [he, AddEquiv.symm_apply_apply]; rfl
  refine ⟨χ', fun h ↦ ?_, ?_⟩
  · simpa [Subtype.ext_iff] using happly h 0 (by simpa using AddSubgroup.mem_sup_left h.property)
  · simpa [Subtype.ext_iff] using
      happly 0 1 (by simpa using AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y))

/-- **Quantitative cyclic character extension**: for any subgroup `H ≤ G` of an abelian group `G`,
any character `χ : H →+ UnitAddCircle`, and any `y ∉ H`, there exists an extension
`χ' : ↥(H ⊔ AddSubgroup.zmultiples y) →+ UnitAddCircle` of `χ` such that
`1 / 6 ≤ ‖χ' ⟨y, _⟩‖`. -/
theorem exists_extension_sup_zmultiples_norm_ge {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (χ : H →+ UnitAddCircle) {y : G} (hy : y ∉ H) :
    ∃ χ' : ↥(H ⊔ AddSubgroup.zmultiples y) →+ UnitAddCircle,
      (∀ h : H, χ' ⟨h.val, AddSubgroup.mem_sup_left h.property⟩ = χ h) ∧
        1 / 6 ≤ ‖χ' ⟨y, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y)⟩‖ := by
  classical
  have hw_ex : ∃ w : UnitAddCircle,
      (∀ (k : ℤ) (hk : k • y ∈ H), χ ⟨k • y, hk⟩ = k • w) ∧ 1 / 6 ≤ ‖w‖ := by
    by_cases hS : ∃ n : ℕ, 0 < n ∧ n • y ∈ H
    · let d : ℕ := Nat.find hS
      have hd_pos : 0 < d := (Nat.find_spec hS).1
      have hdy : d • y ∈ H := (Nat.find_spec hS).2
      have hd_ge_two : 2 ≤ d := by
        have : d ≠ 1 := fun h1 ↦ hy (by simpa [h1] using hdy); omega
      have hdvd_of_mem : ∀ k : ℤ, k • y ∈ H → (d : ℤ) ∣ k := fun k hk ↦ by
        have hdz_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd_pos
        let r : ℤ := k % (d : ℤ); let q : ℤ := k / (d : ℤ)
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg k hdz_pos.ne'
        have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos k hdz_pos
        have hk_eq : k = (d : ℤ) * q + r := (Int.mul_ediv_add_emod k (d : ℤ)).symm
        have hry_mem : r • y ∈ H := by
          have hrel : r • y = k • y - q • (d • y) := by
            calc
              r • y = ((d : ℤ) * q + r) • y - ((d : ℤ) * q) • y := by rw [add_zsmul]; abel
              _ = k • y - (q * (d : ℤ)) • y := by rw [← hk_eq, mul_comm]
              _ = k • y - q • (d • y) := by rw [mul_zsmul, natCast_zsmul]
          rw [hrel]; exact H.sub_mem hk (H.zsmul_mem hdy q)
        let rn : ℕ := r.toNat
        have hrn_cast : (rn : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
        have : rn = 0 := by
          by_contra hrn_ne
          have hrn_mem : rn • y ∈ H := by rwa [← natCast_zsmul, hrn_cast]
          exact Nat.find_min hS (by omega) ⟨Nat.pos_of_ne_zero hrn_ne, hrn_mem⟩
        exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
      let u₀ : UnitAddCircle := χ ⟨d • y, hdy⟩
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective u₀
      let m : ℕ := d / 2
      have hm_two : 2 * m ≤ d := by omega
      have hm_three : d ≤ 3 * m := by omega
      have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      let z₀ : UnitAddCircle := ((r / (d : ℝ) : ℝ) : UnitAddCircle)
      let z₁ : UnitAddCircle := (((r + (m : ℝ)) / (d : ℝ) : ℝ) : UnitAddCircle)
      have hz₀_mul : d • z₀ = u₀ := by
        change d • ((r / (d : ℝ) : ℝ) : UnitAddCircle) = u₀
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ r hdr_pos.ne', hr]
      have hz₁_mul : d • z₁ = u₀ := by
        change d • (((r + (m : ℝ)) / (d : ℝ) : ℝ) : UnitAddCircle) = u₀
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hdr_pos.ne', AddCircle.coe_add,
          show ((m : ℝ) : UnitAddCircle) = 0 by
            rw [show (m : ℝ) = (m : ℤ) • (1 : ℝ) by simp, AddCircle.coe_zsmul,
              AddCircle.coe_period, smul_zero], add_zero, hr]
      have hdiff_norm : 1 / 3 ≤ ‖z₁ - z₀‖ := by
        have hdiff_eq : z₁ - z₀ = (((m : ℝ) / (d : ℝ) : ℝ) : UnitAddCircle) := by
          change (((r + (m : ℝ)) / (d : ℝ) : ℝ) : UnitAddCircle) -
            ((r / (d : ℝ) : ℝ) : UnitAddCircle) = _; rw [← AddCircle.coe_sub]; congr 1; ring
        have hmd_nonneg : 0 ≤ (m : ℝ) / (d : ℝ) := by positivity
        have hmd_half : |(m : ℝ) / (d : ℝ)| ≤ |(1 : ℝ)| / 2 := by
          rw [abs_of_nonneg hmd_nonneg, abs_one, div_le_div_iff₀ hdr_pos two_pos]
          have : 2 * (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm_two
          linarith
        rw [hdiff_eq, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hmd_half,
          abs_of_nonneg hmd_nonneg, div_le_div_iff₀ (by norm_num) hdr_pos]
        have : (d : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hm_three
        linarith
      have htri : ‖z₁ - z₀‖ ≤ ‖z₁‖ + ‖z₀‖ := norm_sub_le z₁ z₀
      rcases (if h0 : 1 / 6 ≤ ‖z₀‖ then ⟨z₀, hz₀_mul, h0⟩ else ⟨z₁, hz₁_mul, by linarith⟩ :
          ∃ w : UnitAddCircle, d • w = u₀ ∧ 1 / 6 ≤ ‖w‖) with ⟨w, hdw, hw_norm⟩
      refine ⟨w, fun k hk ↦ ?_, hw_norm⟩
      rcases hdvd_of_mem k hk with ⟨q, rfl⟩
      rw [show (⟨((d : ℤ) * q) • y, hk⟩ : H) = q • ⟨d • y, hdy⟩ from Subtype.ext
        (by change ((d : ℤ) * q) • y = q • (d • y); rw [mul_comm, mul_zsmul, natCast_zsmul]),
        map_zsmul, show χ ⟨d • y, hdy⟩ = u₀ from rfl, ← hdw, ← natCast_zsmul,
        ← mul_zsmul, mul_comm]
    · refine ⟨(((1 : ℝ) / 2 : ℝ) : UnitAddCircle), fun k hk ↦ ?_,
        by rw [AddCircle.norm_half_period_eq (1 : ℝ), abs_one]; norm_num⟩
      have hk0 : k = 0 := by
        by_contra hkne
        refine hS ⟨k.natAbs, Int.natAbs_pos.mpr hkne, ?_⟩
        rcases Int.natAbs_eq k with hpos | hneg
        · rwa [← natCast_zsmul, ← hpos]
        · rw [← natCast_zsmul, show (k.natAbs : ℤ) = -k by omega, neg_zsmul]; exact H.neg_mem hk
      subst hk0
      rw [show (⟨(0 : ℤ) • y, hk⟩ : H) = 0 from Subtype.ext (by simp), map_zero, zero_zsmul]
  rcases hw_ex with ⟨w, hw_compat, hw_norm⟩
  rcases exists_hom_sup_zmultiples_of_compat H χ y w hw_compat with ⟨χ', hχ'_ext, hχ'_y⟩
  exact ⟨χ', hχ'_ext, hχ'_y ▸ hw_norm⟩

end LacunaryAndExtension

section FlorsTheorem

private lemma false_of_fg_injective_tendsto_zero {H : Type*} [AddCommGroup H] [AddGroup.FG H]
    {z : ℕ → H} (hz_inj : Injective z)
    (hz_lim : Tendsto (fun n ↦ toBohr (z n)) atTop (𝓝 (0 : Bohr H))) : False := by
  classical
  obtain ⟨d, ι, hι_fin, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  have _ : ∀ i : ι, Finite (ZMod (p i ^ e i)) := fun i ↦ by
    have _ : NeZero (p i ^ e i) := ⟨pow_ne_zero (e i) (hp i).ne_zero⟩; exact inferInstance
  have _ : Finite (⨁ i : ι, ZMod (p i ^ e i)) :=
    Finite.of_equiv (∀ i : ι, ZMod (p i ^ e i)) DFinsupp.equivFunOnFintype.symm
  have hunb_exists : ∃ j₀ : Fin d, ∀ N B : ℕ, ∃ n ≥ N, B ≤ ((φ (z n)).1 j₀).natAbs := by
    by_contra! hbounded
    have hcoord_fin : ∀ j : Fin d, (Set.range fun n : ℕ ↦ (φ (z n)).1 j).Finite := fun j ↦ by
      rcases hbounded j with ⟨N, B, hNB⟩
      refine (((Finset.finite_toSet (Finset.range N)).image fun n : ℕ ↦ (φ (z n)).1 j).union
        (Set.finite_Icc (-(B : ℤ)) (B : ℤ))).subset ?_
      rintro _ ⟨n, rfl⟩
      by_cases hn : n < N
      · exact Or.inl ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩
      · let val : ℤ := (φ (z n)).1 j
        have habs : val.natAbs < B := hNB n (Nat.le_of_not_lt hn)
        change val ∈ _ ∪ Set.Icc (-(B : ℤ)) (B : ℤ); exact Or.inr ⟨by omega, by omega⟩
    have hfst_fin : (Set.range fun n : ℕ ↦ (φ (z n)).1).Finite := by
      refine ((Set.Finite.pi' hcoord_fin).image Finsupp.equivFunOnFinite.symm).subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨fun j ↦ (φ (z n)).1 j, fun j ↦ ⟨n, rfl⟩, Finsupp.equivFunOnFinite.symm_apply_apply _⟩
    exact (Set.infinite_range_of_injective (φ.injective.comp hz_inj))
      ((hfst_fin.prod Set.finite_univ).subset <| by rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, trivial⟩)
  rcases hunb_exists with ⟨j₀, hj₀⟩
  let π : H →+ ℤ := { toFun := fun h ↦ (φ h).1 j₀, map_zero' := by simp, map_add' := by simp }
  obtain ⟨α, s, hs_mono, hnorm⟩ :=
    exists_real_strictMono_norm_unitAddCircle_ge (m := fun n ↦ π (z n)) hj₀
  let χ : H →+ UnitAddCircle := (zmultiplesHom UnitAddCircle (α : UnitAddCircle)).comp π
  have hlim0 : Tendsto (fun n : ℕ ↦ χ (z n)) atTop (𝓝 (0 : UnitAddCircle)) := by
    simpa only [Function.comp_def, ofBohr_toBohr, map_zero] using
      ((continuous_character χ).tendsto (0 : Bohr H)).comp hz_lim
  have hnorm_tendsto : Tendsto (fun k : ℕ ↦ ‖χ (z (s k))‖) atTop (𝓝 (0 : ℝ)) :=
    tendsto_norm_zero.comp (hlim0.comp hs_mono.tendsto_atTop)
  rcases Filter.eventually_atTop.mp
      (hnorm_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))) with ⟨K, hK⟩
  have hval_eq : χ (z (s K)) = (((π (z (s K)) : ℝ) * α : ℝ) : UnitAddCircle) := by
    change π (z (s K)) • (α : UnitAddCircle) = _; rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  have hlt := hK K le_rfl; rw [hval_eq] at hlt; linarith [hnorm K]

private structure TowerState {G : Type*} [AddCommGroup G] (z : ℕ → G) where
  bound : ℕ
  subgrp : AddSubgroup G
  le_prefix : subgrp ≤ AddSubgroup.closure (Set.range fun i : Fin bound ↦ z i)
  char : subgrp →+ UnitAddCircle

private def nextTowerIdx {G : Type*} [AddCommGroup G] {z : ℕ → G}
    (hunb : ∀ N : ℕ, ∃ m ≥ N, z m ∉ AddSubgroup.closure (Set.range fun i : Fin N ↦ z i))
    (st : TowerState z) : ℕ := by classical exact Nat.find (hunb st.bound)

private lemma nextTowerIdx_spec {G : Type*} [AddCommGroup G] {z : ℕ → G}
    (hunb : ∀ N : ℕ, ∃ m ≥ N, z m ∉ AddSubgroup.closure (Set.range fun i : Fin N ↦ z i))
    (st : TowerState z) : st.bound ≤ nextTowerIdx hunb st ∧
      z (nextTowerIdx hunb st) ∉ AddSubgroup.closure (Set.range fun i : Fin st.bound ↦ z i) := by
  classical exact Nat.find_spec (hunb st.bound)

private def nextTowerState {G : Type*} [AddCommGroup G] {z : ℕ → G}
    (hunb : ∀ N : ℕ, ∃ m ≥ N, z m ∉ AddSubgroup.closure (Set.range fun i : Fin N ↦ z i))
    (st : TowerState z) : TowerState z :=
  let m := nextTowerIdx hunb st
  have hm_not : z m ∉ st.subgrp := fun h ↦ (nextTowerIdx_spec hunb st).2 (st.le_prefix h)
  { bound := m + 1, subgrp := st.subgrp ⊔ AddSubgroup.zmultiples (z m)
    le_prefix := sup_le (st.le_prefix.trans <| AddSubgroup.closure_mono <| by
        rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt
          (Nat.le_succ_of_le (nextTowerIdx_spec hunb st).1)⟩, rfl⟩)
      (AddSubgroup.zmultiples_le.mpr <| AddSubgroup.subset_closure ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩)
    char := (exists_extension_sup_zmultiples_norm_ge st.subgrp st.char hm_not).choose }

private lemma false_of_unbounded_gen_tendsto_zero {G : Type*} [AddCommGroup G] {z : ℕ → G}
    (hunb : ∀ N : ℕ, ∃ m ≥ N, z m ∉ AddSubgroup.closure (Set.range fun i : Fin N ↦ z i))
    (hz_lim : Tendsto (fun n ↦ toBohr (z n)) atTop (𝓝 (0 : Bohr G))) : False := by
  let seq : ℕ → TowerState z := fun k ↦
    Nat.rec ⟨0, ⊥, bot_le, 0⟩ (fun _ st ↦ nextTowerState hunb st) k
  let s : ℕ → ℕ := fun k ↦ nextTowerIdx hunb (seq k)
  let H : ℕ → AddSubgroup G := fun k ↦ (seq k).subgrp
  let χ : ∀ k : ℕ, H k →+ UnitAddCircle := fun k ↦ (seq k).char
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (s k)) (nextTowerIdx_spec hunb (seq (k + 1))).1
  have hH_step : ∀ k : ℕ, H k ≤ H (k + 1) := fun k ↦
    (le_sup_left : (seq k).subgrp ≤ (seq k).subgrp ⊔ AddSubgroup.zmultiples (z (s k)))
  have hH_mono : Monotone H := monotone_nat_of_le_succ hH_step
  have hχ_step : ∀ (k : ℕ) (x : G) (hx : x ∈ H k),
      χ (k + 1) ⟨x, hH_step k hx⟩ = χ k ⟨x, hx⟩ := fun k x hx ↦
    (exists_extension_sup_zmultiples_norm_ge (seq k).subgrp (seq k).char fun h ↦
      (nextTowerIdx_spec hunb (seq k)).2 ((seq k).le_prefix h)).choose_spec.1 ⟨x, hx⟩
  have hχ_coh : ∀ {k l : ℕ} (hkl : k ≤ l) (x : G) (hx : x ∈ H k),
      χ l ⟨x, hH_mono hkl hx⟩ = χ k ⟨x, hx⟩ := by
    intro k l hkl x hx; induction hkl with
    | refl => rfl
    | @step m hkm ih => exact (hχ_step m x (hH_mono hkm hx)).trans ih
  have hz_mem_succ : ∀ k : ℕ, z (s k) ∈ H (k + 1) := fun k ↦
    AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples (z (s k)))
  have hχ_norm : ∀ k : ℕ, 1 / 6 ≤ ‖χ (k + 1) ⟨z (s k), hz_mem_succ k⟩‖ := fun k ↦
    (exists_extension_sup_zmultiples_norm_ge (seq k).subgrp (seq k).char fun h ↦
      (nextTowerIdx_spec hunb (seq k)).2 ((seq k).le_prefix h)).choose_spec.2
  let Hinf : AddSubgroup G := ⨆ k : ℕ, H k
  have hmem_Hinf : ∀ x : Hinf, ∃ k : ℕ, x.val ∈ H k := fun x ↦
    (AddSubgroup.mem_iSup_of_directed hH_mono.directed_le).mp x.property
  let χinf : Hinf →+ UnitAddCircle :=
    { toFun := fun x ↦ χ (hmem_Hinf x).choose ⟨x.val, (hmem_Hinf x).choose_spec⟩
      map_zero' := map_zero (χ (hmem_Hinf 0).choose)
      map_add' := fun x y ↦ by
        let kx := (hmem_Hinf x).choose; have hkx : x.val ∈ H kx := (hmem_Hinf x).choose_spec
        let ky := (hmem_Hinf y).choose; have hky : y.val ∈ H ky := (hmem_Hinf y).choose_spec
        let kxy := (hmem_Hinf (x + y)).choose
        have hkxy : (x + y).val ∈ H kxy := (hmem_Hinf (x + y)).choose_spec
        change χ kxy ⟨(x + y).val, hkxy⟩ = χ kx ⟨x.val, hkx⟩ + χ ky ⟨y.val, hky⟩
        rw [← hχ_coh (le_max_right (max kx ky) kxy) (x + y).val hkxy,
          ← hχ_coh ((le_max_left kx ky).trans (le_max_left _ kxy)) x.val hkx,
          ← hχ_coh ((le_max_right kx ky).trans (le_max_left _ kxy)) y.val hky, ← map_add]; rfl }
  have hχinf_eq : ∀ (k : ℕ) (x : G) (hx : x ∈ H k),
      χinf ⟨x, AddSubgroup.mem_iSup_of_mem k hx⟩ = χ k ⟨x, hx⟩ := fun k x hx ↦ by
    let elem : Hinf := ⟨x, AddSubgroup.mem_iSup_of_mem k hx⟩
    let k' := (hmem_Hinf elem).choose; have hk' : x ∈ H k' := (hmem_Hinf elem).choose_spec
    change χ k' ⟨x, hk'⟩ = χ k ⟨x, hx⟩
    rw [← hχ_coh (le_max_left k' k) x hk', ← hχ_coh (le_max_right k' k) x hx]
  obtain ⟨ψ, hψ⟩ :=
    AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq Hinf.subtype_injective χinf
  have hlim0 : Tendsto (fun n : ℕ ↦ ψ (z n)) atTop (𝓝 (0 : UnitAddCircle)) := by
    simpa only [Function.comp_def, ofBohr_toBohr, map_zero] using
      ((continuous_character ψ).tendsto (0 : Bohr G)).comp hz_lim
  have hψ_tendsto : Tendsto (fun k : ℕ ↦ ‖ψ (z (s k))‖) atTop (𝓝 (0 : ℝ)) :=
    tendsto_norm_zero.comp (hlim0.comp hs_mono.tendsto_atTop)
  rcases Filter.eventually_atTop.mp
      (hψ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))) with ⟨K, hK⟩
  let elem : Hinf := ⟨z (s K), AddSubgroup.mem_iSup_of_mem (K + 1) (hz_mem_succ K)⟩
  have hψ_val : ψ (z (s K)) = χ (K + 1) ⟨z (s K), hz_mem_succ K⟩ :=
    (DFunLike.congr_fun hψ elem).trans (hχinf_eq (K + 1) (z (s K)) (hz_mem_succ K))
  have hlt := hK K le_rfl; rw [hψ_val] at hlt; linarith [hχ_norm K]

/-- **Flor's theorem (1967) on convergent sequences in the Bohr topology**: if a sequence
`x : ℕ → G` in an abelian group `G` converges to `0` in `Bohr G`, then `x n = 0` eventually. -/
theorem eventually_eq_zero_of_tendsto_zero {G : Type*} [AddCommGroup G] {x : ℕ → G}
    (hx : Tendsto (fun n ↦ toBohr (x n)) atTop (𝓝 (0 : Bohr G))) :
    ∀ᶠ n in atTop, x n = 0 := by
  classical
  by_contra hnot
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, x n ≠ 0 := fun N ↦ by
    by_contra! hall; exact hnot (Filter.eventually_atTop.mpr ⟨N, hall⟩)
  let n₀ : ℕ → ℕ := fun k ↦ Nat.rec (hfreq 0).choose (fun _ prev ↦ (hfreq (prev + 1)).choose) k
  have hn₀_mono : StrictMono n₀ := strictMono_nat_of_lt_succ fun k ↦
    (hfreq (n₀ k + 1)).choose_spec.1
  have hy_ne : ∀ k : ℕ, x (n₀ k) ≠ 0
    | 0 => (hfreq 0).choose_spec.2
    | k + 1 => (hfreq (n₀ k + 1)).choose_spec.2
  let y : ℕ → G := fun k ↦ x (n₀ k)
  have hy_lim : Tendsto (fun k ↦ toBohr (y k)) atTop (𝓝 (0 : Bohr G)) :=
    hx.comp hn₀_mono.tendsto_atTop
  by_cases hy_fin : (Set.range y).Finite
  · have _ : Finite ↥(Set.range y) := hy_fin.to_subtype
    let ySub : ℕ → ↥(Set.range y) := fun k ↦ ⟨y k, ⟨k, rfl⟩⟩
    obtain ⟨⟨_, ⟨k₀, rfl⟩⟩, hb_inf⟩ := Finite.exists_infinite_fiber ySub
    obtain ⟨χ, hχ_ne⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero (hy_ne k₀)
    have hχ_lim : Tendsto (fun k : ℕ ↦ χ (y k)) atTop (𝓝 (0 : UnitAddCircle)) := by
      simpa only [Function.comp_def, ofBohr_toBohr, map_zero] using
        ((continuous_character χ).tendsto (0 : Bohr G)).comp hy_lim
    rcases Filter.eventually_atTop.mp
      (hχ_lim.eventually (isOpen_compl_singleton.mem_nhds hχ_ne.symm)) with ⟨N, hN⟩
    refine (Set.infinite_coe_iff.mp hb_inf) ((Finset.finite_toSet (Finset.range N)).subset
      fun k hk ↦ ?_)
    rw [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff] at hk
    by_contra hkN
    exact hN k (Nat.le_of_not_lt (Finset.mem_range.not.mp hkN)) (congrArg χ hk)
  · have hy_fresh : ∀ (N : ℕ) (F : Finset G), ∃ m ≥ N, y m ∉ F := fun N F ↦ by
      by_contra! hcov
      refine hy_fin ((((Finset.finite_toSet (Finset.range N)).image y).union F.finite_toSet).subset
        ?_)
      rintro _ ⟨m, rfl⟩
      exact if hm : m < N then Or.inl ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), rfl⟩
        else Or.inr (hcov m (Nat.le_of_not_lt hm))
    let stepPair : ℕ × Finset G → ℕ × Finset G := fun p ↦
      let m := (hy_fresh p.1 p.2).choose; (m + 1, insert (y m) p.2)
    let pairs : ℕ → ℕ × Finset G := fun k ↦ Nat.rec (0, ∅) (fun _ p ↦ stepPair p) k
    let r : ℕ → ℕ := fun k ↦ (hy_fresh (pairs k).1 (pairs k).2).choose
    have hr_not_mem : ∀ k : ℕ, y (r k) ∉ (pairs k).2 := fun k ↦
      (hy_fresh (pairs k).1 (pairs k).2).choose_spec.2
    have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (r k))
        (hy_fresh (pairs (k + 1)).1 (pairs (k + 1)).2).choose_spec.1
    have hy_mem_pairs : ∀ {a b : ℕ}, a < b → y (r a) ∈ (pairs b).2 := by
      intro a b hab; induction hab with
      | refl => exact Finset.mem_insert_self (y (r a)) (pairs a).2
      | @step m _ ih => exact Finset.mem_insert_of_mem ih
    let z : ℕ → G := fun k ↦ y (r k)
    have hz_inj : Injective z := fun a b hab ↦ by
      change y (r a) = y (r b) at hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (hr_not_mem b (hab ▸ hy_mem_pairs hlt))
      · rfl
      · exact False.elim (hr_not_mem a (hab.symm ▸ hy_mem_pairs hgt))
    have hz_lim : Tendsto (fun k ↦ toBohr (z k)) atTop (𝓝 (0 : Bohr G)) :=
      hy_lim.comp hr_mono.tendsto_atTop
    by_cases hfg_case : ∃ N : ℕ,
        ∀ m ≥ N, z m ∈ AddSubgroup.closure (Set.range fun i : Fin N ↦ z i)
    · rcases hfg_case with ⟨N, hN⟩
      let H : AddSubgroup G := AddSubgroup.closure (Set.range fun i : Fin N ↦ z i)
      have _ : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).mpr
        ((AddSubgroup.fg_iff H).mpr ⟨Set.range fun i : Fin N ↦ z i, rfl, Set.finite_range _⟩)
      have hz_mem : ∀ m : ℕ, z m ∈ H := fun m ↦
        if hm : m < N then AddSubgroup.subset_closure ⟨⟨m, hm⟩, rfl⟩
        else hN m (Nat.le_of_not_lt hm)
      let zH : ℕ → H := fun m ↦ ⟨z m, hz_mem m⟩
      have hind : IsInducing (map H.subtype) := isInducing_map_of_injective H.subtype_injective
      exact false_of_fg_injective_tendsto_zero (z := zH)
        (fun _ _ h ↦ hz_inj (congrArg Subtype.val h))
        (by rw [hind.tendsto_nhds_iff, map_zero]; exact hz_lim)
    · push Not at hfg_case; exact false_of_unbounded_gen_tendsto_zero hfg_case hz_lim

/-- A sequence `x : ℕ → G` converges to `a` in `Bohr G` if and only if `x n = a` eventually. -/
theorem tendsto_iff_eventually_eq {G : Type*} [AddCommGroup G] {x : ℕ → G} {a : G} :
    Tendsto (fun n ↦ toBohr (x n)) atTop (𝓝 (toBohr a)) ↔ ∀ᶠ n in atTop, x n = a := by
  refine ⟨fun hx ↦ ?_,
    fun hev ↦ tendsto_const_nhds.congr' (hev.mono fun _ h ↦ congrArg toBohr h.symm)⟩
  have hsub : Tendsto (fun n ↦ toBohr (x n - a)) atTop (𝓝 (0 : Bohr G)) := by
    simpa only [Function.comp_def, ← map_sub, sub_self] using
      ((continuous_sub_right (toBohr a)).tendsto (toBohr a)).comp hx
  exact (eventually_eq_zero_of_tendsto_zero hsub).mono fun _ hn ↦ sub_eq_zero.mp hn

/-- Every convergent sequence `u : ℕ → Bohr G` is eventually equal to its limit. -/
theorem eventually_eq_of_tendsto {G : Type*} [AddCommGroup G] {u : ℕ → Bohr G} {a : Bohr G}
    (hu : Tendsto u atTop (𝓝 a)) : ∀ᶠ n in atTop, u n = a :=
  (tendsto_iff_eventually_eq.mp (by simpa using hu :
    Tendsto (fun n ↦ toBohr (ofBohr (u n))) atTop (𝓝 (toBohr (ofBohr a))))).mono
    fun _ hn ↦ ofBohr.injective hn

/-- A sequence `u : ℕ → Bohr G` converges to `a : Bohr G` if and only if `u n = a` eventually. -/
theorem tendsto_iff_eventually_eq_bohr {G : Type*} [AddCommGroup G] {u : ℕ → Bohr G} {a : Bohr G} :
    Tendsto u atTop (𝓝 a) ↔ ∀ᶠ n in atTop, u n = a :=
  ⟨eventually_eq_of_tendsto, fun hev ↦ tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)⟩

/-- Every convergent sequence `u : ℕ → Bohr G` has finite range. -/
theorem finite_range_of_tendsto {G : Type*} [AddCommGroup G] {u : ℕ → Bohr G} {a : Bohr G}
    (hu : Tendsto u atTop (𝓝 a)) : (Set.range u).Finite := by
  rcases Filter.eventually_atTop.mp (eventually_eq_of_tendsto hu) with ⟨N, hN⟩
  refine (((Finset.finite_toSet (Finset.range N)).image u).insert a).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact Set.mem_insert_of_mem a ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩
  · rw [hN n (Nat.le_of_not_lt hn)]; exact Set.mem_insert a _

/-- For every infinite abelian group `G`, the Bohr topology `Bohr G` is not first-countable. -/
theorem not_firstCountableTopology_of_infinite {G : Type*} [AddCommGroup G] [Infinite G] :
    ¬ FirstCountableTopology (Bohr G) := by
  intro hfc; obtain ⟨U, hU⟩ := (𝓝 (0 : Bohr G)).exists_antitone_basis
  have hnot_disc : ¬ DiscreteTopology (Bohr G) := by
    rw [discreteTopology_iff_finite]; exact not_finite_iff_infinite.mpr inferInstance
  have hnonempty_diff : ∀ n : ℕ, ∃ y ∈ U n, y ≠ (0 : Bohr G) := fun n ↦ by
    by_contra! hsub
    have h0_nhds : ({0} : Set (Bohr G)) ∈ 𝓝 (0 : Bohr G) :=
      Filter.mem_of_superset (hU.mem n) fun y hy ↦ Set.mem_singleton_iff.mpr (hsub y hy)
    refine hnot_disc (discreteTopology_iff_forall_isOpen.mpr fun S ↦ isOpen_iff_mem_nhds.mpr
      fun x hx ↦ Filter.mem_of_superset ?_ (Set.singleton_subset_iff.mpr hx))
    rw [show ({x} : Set (Bohr G)) = (Homeomorph.addLeft x) '' {0} by simp]
    simpa using (Homeomorph.addLeft x).isOpenMap.image_mem_nhds h0_nhds
  choose y hyU hy_ne using hnonempty_diff
  have hy_lim : Tendsto y atTop (𝓝 (0 : Bohr G)) := hU.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
    Filter.eventually_atTop.mpr ⟨n, fun m hmn ↦ hU.antitone hmn (hyU m)⟩
  rcases Filter.eventually_atTop.mp (eventually_eq_of_tendsto hy_lim) with ⟨N, hN⟩
  exact hy_ne N (hN N le_rfl)

/-- The Bohr group `Bohr G` is first-countable if and only if `G` is finite. -/
theorem firstCountableTopology_iff_finite {G : Type*} [AddCommGroup G] :
    FirstCountableTopology (Bohr G) ↔ Finite G := by
  refine ⟨fun hfc ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hinf; have _ : Infinite G := not_finite_iff_infinite.mp hinf
    exact not_firstCountableTopology_of_infinite hfc
  · have _ : DiscreteTopology (Bohr G) := (discreteTopology_iff_finite G).mpr inferInstance
    exact inferInstance

/-- For every infinite abelian group `G`, the Bohr group `Bohr G` is not metrizable. -/
theorem not_metrizableSpace_of_infinite {G : Type*} [AddCommGroup G] [Infinite G] :
    ¬ TopologicalSpace.MetrizableSpace (Bohr G) :=
  fun hmet ↦ not_firstCountableTopology_of_infinite
    (TopologicalAddGroup.firstCountableTopology_iff_metrizableSpace.mpr hmet)

/-- The Bohr group `Bohr G` is metrizable if and only if `G` is finite. -/
theorem metrizableSpace_iff_finite {G : Type*} [AddCommGroup G] :
    TopologicalSpace.MetrizableSpace (Bohr G) ↔ Finite G :=
  TopologicalAddGroup.firstCountableTopology_iff_metrizableSpace.symm.trans
    firstCountableTopology_iff_finite
end FlorsTheorem
end Bohr

/-! ### Group Translation Invariance of Character -/
section CharacterHelpers
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private lemma homeomorph_pointCharacter_le (e : X ≃ₜ Y) (x : X) :
    TopologicalSpace.pointCharacter (e x) ≤ TopologicalSpace.pointCharacter x := by
  rcases TopologicalSpace.exists_eq_pointCharacter x with ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩
  rw [← hcard]
  refine (TopologicalSpace.pointCharacter_le_of_isBase
    (ℬ := (fun B : Set X ↦ e.symm ⁻¹' B) '' ℬ) ?_ ?_).trans Cardinal.mk_image_le
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨(hsub hB).1.preimage e.symm.continuous, by simpa using (hsub hB).2⟩
  · rintro U ⟨hUo, hexU⟩
    rcases hbase (e ⁻¹' U) ⟨hUo.preimage e.continuous, hexU⟩ with ⟨B, hB, hBU⟩
    exact ⟨e.symm ⁻¹' B, ⟨B, hB, rfl⟩, fun y hy ↦ by simpa using hBU hy⟩

private lemma homeomorph_pointCharacter_eq (e : X ≃ₜ Y) (x : X) :
    TopologicalSpace.pointCharacter (e x) = TopologicalSpace.pointCharacter x :=
  le_antisymm (homeomorph_pointCharacter_le e x)
    (by simpa using homeomorph_pointCharacter_le e.symm (e x))
end CharacterHelpers

namespace TopologicalSpace
universe u
/-- A topological space `X` is first-countable if and only if `spaceCharacter X ≤ ℵ₀`. -/
theorem firstCountableTopology_iff_spaceCharacter_le_aleph0 {X : Type u} [TopologicalSpace X] :
    FirstCountableTopology X ↔ spaceCharacter X ≤ Cardinal.aleph0 := by
  refine ⟨fun _ ↦ ?_, fun hchar ↦ ⟨fun x ↦ ?_⟩⟩
  · rcases isEmpty_or_nonempty X with _ | _
    · simp
    · refine ciSup_le fun x ↦ ?_
      obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
      let f : ULift.{u} ℕ → Set X := fun n ↦ interior (U n.down)
      refine (pointCharacter_le_of_isBase (ℬ := Set.range f) ?_ ?_).trans
        (Cardinal.mk_range_le.trans (by simp))
      · rintro _ ⟨n, rfl⟩; exact ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr (hU.mem n.down)⟩
      · rintro W ⟨hWo, hxW⟩
        rcases hU.toHasBasis.mem_iff.mp (hWo.mem_nhds hxW) with ⟨n, -, hnW⟩
        exact ⟨f (ULift.up n), ⟨ULift.up n, rfl⟩, interior_subset.trans hnW⟩
  · have hx_le := (pointCharacter_le_spaceCharacter x).trans hchar
    rcases exists_eq_pointCharacter x with ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩
    have _ : Countable ↥ℬ :=
      Set.countable_coe_iff.mpr (Cardinal.mk_le_aleph0_iff.mp (hcard.trans_le hx_le))
    exact (⟨fun S ↦ ⟨fun hS ↦ by
      rcases mem_nhds_iff.mp hS with ⟨U, hUS, hUo, hxU⟩
      rcases hbase U ⟨hUo, hxU⟩ with ⟨B, hB, hBU⟩
      exact ⟨⟨B, hB⟩, trivial, hBU.trans hUS⟩,
      fun ⟨B, _, hBS⟩ ↦ Filter.mem_of_superset ((hsub B.property).1.mem_nhds
          (hsub B.property).2) hBS⟩⟩ :
      (𝓝 x).HasBasis (fun _ : ↥ℬ ↦ True) Subtype.val).isCountablyGenerated
end TopologicalSpace

namespace TopologicalGroup
universe u
section CharacterHomogeneity
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a topological group `G`, the local character at every point equals that at `1`. -/
@[to_additive TopologicalAddGroup.pointCharacter_eq_zero /-- In a topological additive group `G`,
  the local character at every point equals the local character at `0`. -/]
theorem pointCharacter_eq_one (x : G) :
    TopologicalSpace.pointCharacter x = TopologicalSpace.pointCharacter (1 : G) := by
  simpa using homeomorph_pointCharacter_eq (Homeomorph.mulLeft x) (1 : G)

variable (G) in
/-- In a topological group `G`, the space character equals the local character at `1`. -/
@[to_additive TopologicalAddGroup.spaceCharacter_eq_pointCharacter_zero /-- In a topological
  additive group `G`, the space character equals the local character at `0`. -/]
theorem spaceCharacter_eq_pointCharacter_one :
    TopologicalSpace.spaceCharacter G = TopologicalSpace.pointCharacter (1 : G) :=
  le_antisymm (ciSup_le fun x ↦ (pointCharacter_eq_one x).le)
    (TopologicalSpace.pointCharacter_le_spaceCharacter (1 : G))

/-- A topological group `G` is first-countable if and only if `pointCharacter (1 : G) ≤ ℵ₀`. -/
@[to_additive TopologicalAddGroup.firstCountableTopology_iff_pointCharacter_zero_le_aleph0 /-- A
  topological additive group `G` is first-countable iff `pointCharacter (0 : G) ≤ ℵ₀`. -/]
theorem firstCountableTopology_iff_pointCharacter_one_le_aleph0 :
    FirstCountableTopology G ↔ TopologicalSpace.pointCharacter (1 : G) ≤ Cardinal.aleph0 := by
  rw [TopologicalSpace.firstCountableTopology_iff_spaceCharacter_le_aleph0,
    spaceCharacter_eq_pointCharacter_one]
end CharacterHomogeneity

/-- First-countability characterization via `spaceCharacter ≤ ℵ₀` in `TopologicalGroup`. -/
theorem firstCountableTopology_iff_spaceCharacter_le_aleph0 {G : Type u} [TopologicalSpace G] :
    FirstCountableTopology G ↔ TopologicalSpace.spaceCharacter G ≤ Cardinal.aleph0 :=
  TopologicalSpace.firstCountableTopology_iff_spaceCharacter_le_aleph0
end TopologicalGroup

namespace TopologicalAddGroup
universe u
/-- First-countability characterization via `spaceCharacter ≤ ℵ₀` in `TopologicalAddGroup`. -/
theorem firstCountableTopology_iff_spaceCharacter_le_aleph0 {G : Type u} [TopologicalSpace G] :
    FirstCountableTopology G ↔ TopologicalSpace.spaceCharacter G ≤ Cardinal.aleph0 :=
  TopologicalSpace.firstCountableTopology_iff_spaceCharacter_le_aleph0
end TopologicalAddGroup

/-! ### Coarser First-Countable Group Topologies and Arhangel'skiĭ's Condensation Theorem -/
namespace GroupTopology
universe u

private lemma exists_symm_nhds_one_cube_subset {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ W' : Set G, W' ∈ 𝓝 (1 : G) ∧ W'⁻¹ = W' ∧ W' * W' * W' ⊆ W := by
  obtain ⟨A, hA, hAW⟩ := exists_nhds_one_split hW; obtain ⟨B, hB, hBA⟩ := exists_nhds_one_split hA
  have h1B : (1 : G) ∈ B := mem_of_mem_nhds hB
  refine ⟨B ∩ B⁻¹, inter_mem hB (inv_mem_nhds_one G hB), by ext x; simp [and_comm], ?_⟩
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
  exact hAW (x * y) (hBA x hx.1 y hy.1) z (by simpa using hBA z hz.1 1 h1B)

private lemma isTopologicalGroup_of_rightInvariant_pseudoMetric_comm {G : Type u} [CommGroup G]
    (m : PseudoMetricSpace G) (hd : TopologicalGroup.IsRightInvariantDist (@dist G m.toDist)) :
    @IsTopologicalGroup G m.toUniformSpace.toTopologicalSpace _ := by
  let _ : PseudoMetricSpace G := m
  refine { continuous_mul := (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).continuous,
           continuous_inv := (Isometry.of_dist_eq fun x y ↦ ?_).continuous }
  · calc
      dist (p.1 * p.2) (q.1 * q.2)
          ≤ dist (p.1 * p.2) (q.1 * p.2) + dist (q.1 * p.2) (q.1 * q.2) := dist_triangle _ _ _
      _ = dist p.1 q.1 + dist p.2 q.2 := by
        rw [hd p.1 q.1 p.2, mul_comm q.1 p.2, mul_comm q.1 q.2, hd p.2 q.2 q.1]
      _ ≤ max (dist p.1 q.1) (dist p.2 q.2) + max (dist p.1 q.1) (dist p.2 q.2) :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = (2 : ℝ≥0) * dist p q := by change _ = (2 : ℝ) * max _ _; ring
  · rw [← hd x⁻¹ y⁻¹ (x * y), inv_mul_cancel_left x y, mul_comm x y, inv_mul_cancel_left y x,
      dist_comm]

/-- **Single-neighborhood coarser first-countable group topology**: for any commutative group `G`,
group topology `τ : GroupTopology G`, and `U ∈ 𝓝 1`, there exists `σ : GroupTopology G` with
`τ ≤ σ`, `FirstCountableTopology` for `σ`, and `U ∈ 𝓝 1` in `σ`. -/
theorem exists_firstCountable_ge_mem_nhds {G : Type u} [CommGroup G] (τ : GroupTopology G)
    {U : Set G} (hU : U ∈ @nhds G τ.toTopologicalSpace 1) :
    ∃ σ : GroupTopology G, τ ≤ σ ∧ @FirstCountableTopology G σ.toTopologicalSpace ∧
      U ∈ @nhds G σ.toTopologicalSpace 1 := by
  classical
  let _ : TopologicalSpace G := τ.toTopologicalSpace
  have _ : IsTopologicalGroup G := τ.toIsTopologicalGroup
  let shrink : {W : Set G // W ∈ 𝓝 (1 : G)} → {W : Set G // W ∈ 𝓝 (1 : G)} := fun W ↦
    ⟨(exists_symm_nhds_one_cube_subset W.property).choose,
      (exists_symm_nhds_one_cube_subset W.property).choose_spec.1⟩
  let Vsub : ℕ → {W : Set G // W ∈ 𝓝 (1 : G)} := fun n ↦
    Nat.rec (shrink ⟨U, hU⟩) (fun _ prev ↦ shrink prev) n
  let V : ℕ → Set G := fun n ↦ (Vsub n).val
  have hV_one : ∀ n : ℕ, (1 : G) ∈ V n := fun n ↦ mem_of_mem_nhds (Vsub n).property
  have hV_symm : ∀ n : ℕ, (V n)⁻¹ = V n
    | 0 => (exists_symm_nhds_one_cube_subset hU).choose_spec.2.1
    | n + 1 => (exists_symm_nhds_one_cube_subset (Vsub n).property).choose_spec.2.1
  have hV0_sub : V 0 ⊆ U := fun x hx ↦ by
    simpa using (exists_symm_nhds_one_cube_subset hU).choose_spec.2.2
      (Set.mul_mem_mul (Set.mul_mem_mul hx (hV_one 0)) (hV_one 0))
  have hV_cube : ∀ n : ℕ, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n := fun n ↦
    (exists_symm_nhds_one_cube_subset (Vsub n).property).choose_spec.2.2
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun n x hx ↦ by
    simpa using hV_cube n (Set.mul_mem_mul (Set.mul_mem_mul hx (hV_one (n + 1))) (hV_one (n + 1)))
  let d := TopologicalGroup.birkhoffKakutaniPreNNDist V
  have hd_self : ∀ x, d x x = 0 := TopologicalGroup.birkhoffKakutaniPreNNDist_self hV_one
  have hd_comm : ∀ x y, d x y = d y x := TopologicalGroup.birkhoffKakutaniPreNNDist_comm hV_symm
  let m : PseudoMetricSpace G := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
  have hd_inv := TopologicalGroup.isRightInvariantDist_ofPreNNDist d hd_self hd_comm
    (TopologicalGroup.birkhoffKakutaniPreNNDist_mul_right V)
  have hdist_le := PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm
  have hd_le := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm
    (TopologicalGroup.birkhoffKakutaniPreNNDist_four_point_le hV_anti hV_cube)
  let σ : GroupTopology G := ⟨m.toUniformSpace.toTopologicalSpace,
    isTopologicalGroup_of_rightInvariant_pseudoMetric_comm m hd_inv⟩
  refine ⟨σ, ?_, by let _ : PseudoMetricSpace G := m; exact inferInstance, ?_⟩
  · rw [← GroupTopology.toTopologicalSpace_le, le_iff_nhds]; intro x
    rw [(@Metric.nhds_basis_ball G m x).ge_iff]; intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpre_nhds : (fun y : G ↦ y * x⁻¹) ⁻¹' V n ∈ @nhds G τ.toTopologicalSpace x := by
      simpa using (Homeomorph.mulRight x⁻¹).continuous.continuousAt.preimage_mem_nhds
        (by simpa using (Vsub n).property)
    refine Filter.mem_of_superset hpre_nhds fun y hy ↦ ?_
    change @dist G m.toDist y x < ε; rw [@dist_comm G m y x]
    refine (hdist_le x y).trans_lt (lt_of_le_of_lt ?_ hn)
    dsimp only [d]; rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]; split_ifs with h
    · have hgt : n < Nat.find h := by by_contra! hle_n; exact Nat.find_spec h (hV_anti hle_n hy)
      simpa using (pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt.le :
        (1 / 2 : ℝ) ^ Nat.find h ≤ (1 / 2 : ℝ) ^ n)
    · positivity
  · refine Filter.mem_of_superset (@Metric.ball_mem_nhds G m 1 (1 / 4) (by norm_num))
      fun y hy ↦ hV0_sub ?_
    change @dist G m.toDist y 1 < 1 / 4 at hy; rw [@dist_comm G m y 1] at hy
    by_contra hy0; have hy0' : y * (1 : G)⁻¹ ∉ V 0 := by simpa using hy0
    have hval : d 1 y = 1 := by
      dsimp only [d]; rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]; split_ifs with h
      · rw [Nat.le_zero.mp (Nat.find_min' h hy0'), pow_zero]
      · exact False.elim (h ⟨0, hy0'⟩)
    have hd_one : (d 1 y : ℝ) = 1 := by exact_mod_cast hval
    linarith [hd_le 1 y]
end GroupTopology

namespace AddGroupTopology
universe u
/-- Additive **single-neighborhood coarser first-countable group topology**: for any abelian group
`G`, `τ : AddGroupTopology G`, and `U ∈ 𝓝 0`, there exists `σ : AddGroupTopology G` with `τ ≤ σ`,
`FirstCountableTopology` for `σ`, and `U ∈ 𝓝 0` in `σ`. -/
theorem exists_firstCountable_ge_mem_nhds {G : Type u} [AddCommGroup G] (τ : AddGroupTopology G)
    {U : Set G} (hU : U ∈ @nhds G τ.toTopologicalSpace 0) :
    ∃ σ : AddGroupTopology G, τ ≤ σ ∧ @FirstCountableTopology G σ.toTopologicalSpace ∧
      U ∈ @nhds G σ.toTopologicalSpace 0 := by
  let τM : GroupTopology (Multiplicative G) := ⟨τ.toTopologicalSpace,
    let _ : TopologicalSpace G := τ.toTopologicalSpace
    have _ : IsTopologicalAddGroup G := τ.toIsTopologicalAddGroup; inferInstance⟩
  obtain ⟨σM, hle, hfc, hUσ⟩ := GroupTopology.exists_firstCountable_ge_mem_nhds τM hU
  exact ⟨⟨σM.toTopologicalSpace,
    let _ : TopologicalSpace (Multiplicative G) := σM.toTopologicalSpace
    have _ : IsTopologicalGroup (Multiplicative G) := σM.toIsTopologicalGroup
    inferInstanceAs (IsTopologicalAddGroup (Additive (Multiplicative G)))⟩, hle, hfc, hUσ⟩
end AddGroupTopology

attribute [to_additive existing] GroupTopology.exists_firstCountable_ge_mem_nhds

namespace GroupTopology
universe u
/-- **Arhangel'skiĭ's character condensation theorem for infinite commutative groups**: every
Hausdorff group topology `τ` on an infinite commutative group `G` admits a coarser Hausdorff group
topology `σ` (`τ ≤ σ`) satisfying `spaceCharacter ≤ #G`. -/
@[to_additive /-- **Arhangel'skiĭ's character condensation theorem for infinite abelian groups**:
  every Hausdorff additive group topology `τ` on an infinite abelian group `G` admits a coarser
  Hausdorff additive group topology `σ` (`τ ≤ σ`) satisfying `spaceCharacter ≤ #G`. -/]
theorem exists_t2_ge_spaceCharacter_le_mk {G : Type u} [CommGroup G] [Infinite G]
    (τ : GroupTopology G) (hτ : @T2Space G τ.toTopologicalSpace) :
    ∃ σ : GroupTopology G, τ ≤ σ ∧ @T2Space G σ.toTopologicalSpace ∧
      @TopologicalSpace.spaceCharacter G σ.toTopologicalSpace ≤ #G := by
  let ι : Type u := {g : G // g ≠ 1}
  have h_each : ∀ i : ι, ∃ ρ : GroupTopology G, τ ≤ ρ ∧
      @FirstCountableTopology G ρ.toTopologicalSpace ∧
      ({i.val}ᶜ : Set G) ∈ @nhds G ρ.toTopologicalSpace 1 := fun i ↦
    exists_firstCountable_ge_mem_nhds τ
      (by let _ : TopologicalSpace G := τ.toTopologicalSpace
          exact isOpen_compl_singleton.mem_nhds i.property.symm)
  choose ρ hρ_le hρ_fc hρ_sep using h_each
  let σ : GroupTopology G := ⨅ i : ι, ρ i
  have hσ_t2 : @T2Space G σ.toTopologicalSpace := by
    let _ : TopologicalSpace G := σ.toTopologicalSpace
    have _ : IsTopologicalGroup G := σ.toIsTopologicalGroup
    rw [IsTopologicalGroup.t2Space_iff_one_closed, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg; have hg_ne : g ≠ 1 := Set.mem_compl_singleton_iff.mp hg
    have hle_i := GroupTopology.toTopologicalSpace_le.mpr (iInf_le ρ ⟨g, hg_ne⟩)
    rcases mem_nhds_iff.mp ((le_iff_nhds _ _).mp hle_i 1 (hρ_sep ⟨g, hg_ne⟩)) with
      ⟨W, hWg, hW_open, h1W⟩
    refine Filter.mem_of_superset (((Homeomorph.mulLeft g).isOpenMap _ hW_open.inv).mem_nhds
      ⟨1, by simpa using h1W, by simp⟩) fun y ⟨w, hw, hy⟩ hy1 ↦ ?_
    subst hy; have hgw_eq : g = w⁻¹ := eq_inv_of_mul_eq_one_left (Set.mem_singleton_iff.mp hy1)
    exact hWg (hgw_eq ▸ Set.mem_inv.mp hw) (Set.mem_singleton g)
  have hσ_char : @TopologicalSpace.spaceCharacter G σ.toTopologicalSpace ≤ #G := by
    have h_open_base : ∀ i : ι, ∃ U : ℕ → Set G,
        (∀ n : ℕ, @IsOpen G (ρ i).toTopologicalSpace (U n) ∧ (1 : G) ∈ U n) ∧
          (@nhds G (ρ i).toTopologicalSpace 1).HasBasis (fun _ : ℕ ↦ True) U := fun i ↦ by
      let _ : TopologicalSpace G := (ρ i).toTopologicalSpace
      have _ : FirstCountableTopology G := hρ_fc i
      obtain ⟨W, hW⟩ := (𝓝 (1 : G)).exists_antitone_basis
      refine ⟨fun n ↦ interior (W n),
        fun n ↦ ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr (hW.mem n)⟩,
        ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hnS⟩ ↦
          Filter.mem_of_superset (interior_mem_nhds.mpr (hW.mem n)) hnS⟩⟩⟩
      rcases mem_nhds_iff.mp hS with ⟨O, hOS, hOo, h1O⟩
      rcases hW.toHasBasis.mem_iff.mp (hOo.mem_nhds h1O) with ⟨n, -, hnO⟩
      exact ⟨n, trivial, interior_subset.trans (hnO.trans hOS)⟩
    choose U hU_open hU_basis using h_open_base
    let _ : TopologicalSpace G := σ.toTopologicalSpace
    have _ : IsTopologicalGroup G := σ.toIsTopologicalGroup
    rw [TopologicalGroup.spaceCharacter_eq_pointCharacter_one G]
    let α : Type u := ι × ULift.{u} ℕ
    let B : List α → Set G := fun L ↦ L.foldr (fun p acc ↦ U p.1 p.2.down ∩ acc) Set.univ
    have hB_open_one : ∀ L : List α, IsOpen (B L) ∧ (1 : G) ∈ B L := by
      intro L; induction L with
      | nil => exact ⟨isOpen_univ, Set.mem_univ _⟩
      | cons p L ih =>
        have hle_p := GroupTopology.toTopologicalSpace_le.mpr (iInf_le ρ p.1)
        exact ⟨(hle_p _ (hU_open p.1 p.2.down).1).inter ih.1, (hU_open p.1 p.2.down).2, ih.2⟩
    have hB_is_base : ∀ S ∈ TopologicalSpace.openNhds (1 : G), ∃ V ∈ Set.range B, V ⊆ S := by
      rintro S ⟨hSo, h1S⟩
      have hS_nhds : S ∈ @nhds G (⨅ i : ι, (ρ i).toTopologicalSpace) 1 := by
        rw [← GroupTopology.toTopologicalSpace_iInf]; exact hSo.mem_nhds h1S
      rw [nhds_iInf] at hS_nhds
      refine Filter.iInf_sets_induct hS_nhds ⟨B [], ⟨[], rfl⟩, Set.Subset.rfl⟩ ?_
      rintro i S₁ S₂ hS₁ ⟨_, ⟨L₂, rfl⟩, hL₂⟩
      rcases (hU_basis i).mem_iff.mp hS₁ with ⟨n, -, hnS₁⟩
      exact ⟨B ((i, ULift.up n) :: L₂), ⟨(i, ULift.up n) :: L₂, rfl⟩,
        Set.inter_subset_inter hnS₁ hL₂⟩
    have hchar_le_range := TopologicalSpace.pointCharacter_le_of_isBase
      (by rintro _ ⟨L, rfl⟩; exact hB_open_one L) hB_is_base
    obtain ⟨g₀, hg₀⟩ : ∃ g : G, g ≠ 1 := exists_ne (1 : G)
    have _ : Nonempty ι := ⟨⟨g₀, hg₀⟩⟩
    have _ : Infinite (ULift.{u} ℕ) :=
      Equiv.ulift.{u, 0}.infinite_iff.mpr (inferInstance : Infinite ℕ)
    have _ : Infinite α := Prod.infinite_of_right
    calc
      TopologicalSpace.pointCharacter (1 : G) ≤ #(Set.range B) := hchar_le_range
      _ ≤ #(List α) := Cardinal.mk_range_le
      _ = #ι * Cardinal.aleph0 := by rw [Cardinal.mk_list_eq_mk α]; simp [α]
      _ ≤ #G * #G := mul_le_mul' (Cardinal.mk_subtype_le _) (Cardinal.aleph0_le_mk G)
      _ = #G := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)
  exact ⟨σ, le_iInf hρ_le, hσ_t2, hσ_char⟩

/-- Every Hausdorff group topology `τ` on a countably infinite commutative group `G` admits a
coarser Hausdorff first-countable group topology `σ` (`τ ≤ σ`). -/
@[to_additive /-- Every Hausdorff additive group topology `τ` on a countably infinite abelian
  group `G` admits a coarser Hausdorff first-countable additive group topology `σ` (`τ ≤ σ`). -/]
theorem exists_t2_firstCountable_ge_of_countable {G : Type u} [CommGroup G] [Infinite G]
    [Countable G] (τ : GroupTopology G) (hτ : @T2Space G τ.toTopologicalSpace) :
    ∃ σ : GroupTopology G, τ ≤ σ ∧ @T2Space G σ.toTopologicalSpace ∧
      @FirstCountableTopology G σ.toTopologicalSpace := by
  obtain ⟨σ, hle, ht2, hchar⟩ := exists_t2_ge_spaceCharacter_le_mk τ hτ
  let _ : TopologicalSpace G := σ.toTopologicalSpace
  exact ⟨σ, hle, ht2, TopologicalSpace.firstCountableTopology_iff_spaceCharacter_le_aleph0.mpr
    (hchar.trans Cardinal.mk_le_aleph0)⟩
end GroupTopology

namespace Bohr
/-- For every infinite abelian group `G`, `ℵ₀ < spaceCharacter (Bohr G)`. -/
theorem aleph0_lt_spaceCharacter_of_infinite {G : Type*} [AddCommGroup G] [Infinite G] :
    Cardinal.aleph0 < TopologicalSpace.spaceCharacter (Bohr G) :=
  not_le.mp fun hle ↦ not_firstCountableTopology_of_infinite
    (TopologicalAddGroup.firstCountableTopology_iff_spaceCharacter_le_aleph0.mpr hle)

/-! ### Bohr `AddGroupTopology` Bundle and Concrete Witnesses on `ℤ` and `ZMod 2` -/
section Witnesses
/-- The **Bohr additive group topology** on an abelian group `G`, packaged in `AddGroupTopology G`
via transport along `Bohr.toBohr`. -/
def addGroupTopology (G : Type*) [AddCommGroup G] : AddGroupTopology G where
  toTopologicalSpace := TopologicalSpace.induced (toBohr (G := G)) inferInstance
  continuous_add := by
    let _ : TopologicalSpace G := TopologicalSpace.induced (toBohr (G := G)) inferInstance
    have hind : IsInducing (toBohr (G := G)) := ⟨rfl⟩
    rw [hind.continuous_iff, show (toBohr (G := G)) ∘ (fun p : G × G ↦ p.1 + p.2) =
        fun p : G × G ↦ toBohr p.1 + toBohr p.2 from funext fun p ↦ map_add toBohr p.1 p.2]
    exact (hind.continuous.comp continuous_fst).add (hind.continuous.comp continuous_snd)
  continuous_neg := by
    let _ : TopologicalSpace G := TopologicalSpace.induced (toBohr (G := G)) inferInstance
    have hind : IsInducing (toBohr (G := G)) := ⟨rfl⟩
    rw [hind.continuous_iff, show (toBohr (G := G)) ∘ (fun g : G ↦ -g) =
        fun g : G ↦ -toBohr g from funext fun g ↦ map_neg toBohr g]
    exact hind.continuous.neg

lemma addGroupTopology_def (G : Type*) [AddCommGroup G] :
    (addGroupTopology G).toTopologicalSpace =
      TopologicalSpace.induced (toBohr (G := G)) inferInstance := rfl

@[simp, grind =]
theorem toTopologicalSpace_addGroupTopology (G : Type*) [AddCommGroup G] :
    (addGroupTopology G).toTopologicalSpace =
      TopologicalSpace.induced (toBohr (G := G)) inferInstance := rfl

/-- `Bohr.addGroupTopology G` is Hausdorff for every abelian group `G`. -/
theorem t2Space_addGroupTopology (G : Type*) [AddCommGroup G] :
    @T2Space G (addGroupTopology G).toTopologicalSpace := by
  let _ : TopologicalSpace G := (addGroupTopology G).toTopologicalSpace
  exact (⟨⟨rfl⟩, toBohr.injective⟩ : IsEmbedding (toBohr (G := G))).t2Space

/-- Negative witness: `Bohr ℤ` is not first-countable. -/
theorem not_firstCountableTopology_int : ¬ FirstCountableTopology (Bohr ℤ) :=
  not_firstCountableTopology_of_infinite

/-- Negative witness: `Bohr ℤ` has uncountable character (`ℵ₀ < spaceCharacter (Bohr ℤ)`). -/
theorem aleph0_lt_spaceCharacter_int :
    Cardinal.aleph0 < TopologicalSpace.spaceCharacter (Bohr ℤ) :=
  aleph0_lt_spaceCharacter_of_infinite

/-- Positive witness: `Bohr (ZMod 2)` is first-countable. -/
theorem firstCountableTopology_zmod_two : FirstCountableTopology (Bohr (ZMod 2)) :=
  firstCountableTopology_iff_finite.mpr inferInstance

/-- Positive witness: `Bohr (ZMod 2)` has countable character (`spaceCharacter ≤ ℵ₀`). -/
theorem spaceCharacter_zmod_two_le_aleph0 :
    TopologicalSpace.spaceCharacter (Bohr (ZMod 2)) ≤ Cardinal.aleph0 :=
  TopologicalAddGroup.firstCountableTopology_iff_spaceCharacter_le_aleph0.mp
    firstCountableTopology_zmod_two

/-- Negative witness: `n ↦ Bohr.toBohr (n : ℤ)` does not converge to `0` in `Bohr ℤ`. -/
theorem not_tendsto_natCast_int :
    ¬ Filter.Tendsto (fun n : ℕ ↦ Bohr.toBohr (n : ℤ)) Filter.atTop (nhds 0) := by
  intro h; rcases Filter.eventually_atTop.mp (eventually_eq_zero_of_tendsto_zero h) with ⟨N, hN⟩
  exact Nat.succ_ne_zero N (Int.natCast_eq_zero.mp (hN (N + 1) (Nat.le_succ N)))

/-- Positive witness: `n ↦ Bohr.toBohr (0 : ℤ)` converges to `0` in `Bohr ℤ`. -/
theorem tendsto_const_zero_int :
    Filter.Tendsto (fun _ : ℕ ↦ Bohr.toBohr (0 : ℤ)) Filter.atTop (nhds 0) := by simp
end Witnesses
end Bohr

namespace AddGroupTopology
/-- Concrete condensation witness on `ℤ`: `Bohr.addGroupTopology ℤ` admits a strictly coarser (`<`)
Hausdorff first-countable additive group topology on `ℤ`. -/
theorem exists_t2_firstCountable_gt_bohr_int :
    ∃ σ : AddGroupTopology ℤ, Bohr.addGroupTopology ℤ < σ ∧
      @T2Space ℤ σ.toTopologicalSpace ∧ @FirstCountableTopology ℤ σ.toTopologicalSpace := by
  obtain ⟨σ, hle, ht2, hfc⟩ := exists_t2_firstCountable_ge_of_countable
    (Bohr.addGroupTopology ℤ) (Bohr.t2Space_addGroupTopology ℤ)
  refine ⟨σ, lt_of_le_of_ne hle fun heq ↦ ?_, ht2, hfc⟩
  have _ : @FirstCountableTopology ℤ (Bohr.addGroupTopology ℤ).toTopologicalSpace := heq ▸ hfc
  let _ : TopologicalSpace ℤ := (Bohr.addGroupTopology ℤ).toTopologicalSpace
  let e : ℤ ≃ₜ Bohr ℤ := ⟨(Bohr.toBohr (G := ℤ)).toEquiv, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩
  exact Bohr.not_firstCountableTopology_int e.symm.isInducing.firstCountableTopology
end AddGroupTopology
end
