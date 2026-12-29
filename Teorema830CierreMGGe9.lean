import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CuadradosMagicos3x3.Nivel3.Seccion8_48.N17mG1

/-!
# Teorema #830 de MILO (`cierre_universal_mG_ge_9_Nstar_le_156`)

Extracto puro, fiel y autocontenido del Teorema `#830` del Índice Maestro de MILO,
procedente de `FORMAL_N3/N17mG1_8_48.lean` (Sección 8.48, líneas 235–256), junto con sus
dos lemas pitagóricos directos (`cota_pitagorica_potencia_prima` y
`cota_maestra_subcaso_C_potencia_prima`).

Certifica incondicionalmente el cierre del **100 % de `m_G ≥ 9`** para todo `N_* ≤ 156`
(en particular `N_* ∈ {17, 25, 41, 65, 73, 89, 97, 113, 137, 145, 153}`) y toda potencia
prima impar `F.natAbs = p ^ e ≥ 25`.
-/

/-- Lema maestro pitagórico: si `g^2 = z^2 * F^2 + u_tilde^2` con `F.natAbs = p ^ e`
    (`p` primo impar), `Nat.Coprime g.natAbs F.natAbs`, `z ≠ 0` y `u_tilde ≠ 0`,
    entonces `F^2 + 1 ≤ 2 * (g.natAbs : ℤ)`. -/
theorem cota_pitagorica_potencia_prima
    (g F z u_tilde : ℤ) (p e : ℕ)
    (hp : Nat.Prime p)
    (hp_ne2 : p ≠ 2)
    (hF_pow : F.natAbs = p ^ e)
    (hcop_gF : Nat.Coprime g.natAbs F.natAbs)
    (hz_ne : z ≠ 0)
    (hu_ne : u_tilde ≠ 0)
    (hg : g ^ 2 = z ^ 2 * F ^ 2 + u_tilde ^ 2) :
    F ^ 2 + 1 ≤ 2 * (g.natAbs : ℤ) := by
  set gN := g.natAbs
  set FN := F.natAbs
  set zN := z.natAbs
  set uN := u_tilde.natAbs
  have hg_nat : gN ^ 2 = zN ^ 2 * FN ^ 2 + uN ^ 2 := by
    have hz_eq : ((gN ^ 2 : ℕ) : ℤ) = ((zN ^ 2 * FN ^ 2 + uN ^ 2 : ℕ) : ℤ) := by
      push_cast; simp [gN, zN, FN, uN, hg]
    exact Int.ofNat.inj hz_eq
  have huN_pos : 0 < uN := Int.natAbs_pos.mpr hu_ne
  have hzN_pos : 0 < zN := Int.natAbs_pos.mpr hz_ne
  have hFN_pos : 0 < FN := by rw [hF_pow]; exact pow_pos hp.pos e
  have huN_lt_gN : uN < gN := by
    have hprod_pos : 0 < zN ^ 2 * FN ^ 2 := by positivity
    nlinarith
  set d := Nat.gcd gN uN
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right gN huN_pos
  obtain ⟨g0, hg0⟩ := Nat.gcd_dvd_left gN uN
  obtain ⟨u0, hu0⟩ := Nat.gcd_dvd_right gN uN
  have hcop_g0u0 : Nat.Coprime g0 u0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : d * Nat.gcd g0 u0 = d * 1 := by
      rw [← Nat.gcd_mul_left, ← hg0, ← hu0, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  have hu0_pos : 0 < u0 := by nlinarith
  have hu0_lt_g0 : u0 < g0 := by nlinarith
  have hg0_le_gN : g0 ≤ gN := by nlinarith
  have hcop_dF : Nat.Coprime d FN :=
    hcop_gF.coprime_dvd_left (Nat.gcd_dvd_left gN uN)
  have hdiff_nat : (g0 - u0) * (g0 + u0) + u0 ^ 2 = g0 ^ 2 := by
    have hz : (((g0 - u0) * (g0 + u0) + u0 ^ 2 : ℕ) : ℤ) = ((g0 ^ 2 : ℕ) : ℤ) := by
      have hsub : ((g0 - u0 : ℕ) : ℤ) = (g0 : ℤ) - (u0 : ℤ) := Int.ofNat_sub hu0_lt_g0.le
      push_cast; rw [hsub]; ring
    exact Int.ofNat.inj hz
  have hd2_diff : d ^ 2 * ((g0 - u0) * (g0 + u0)) = zN ^ 2 * FN ^ 2 := by
    have hsum : d ^ 2 * ((g0 - u0) * (g0 + u0)) + uN ^ 2 = zN ^ 2 * FN ^ 2 + uN ^ 2 := by
      calc d ^ 2 * ((g0 - u0) * (g0 + u0)) + uN ^ 2
          = d ^ 2 * ((g0 - u0) * (g0 + u0)) + (d * u0) ^ 2 := by rw [hu0]
        _ = d ^ 2 * ((g0 - u0) * (g0 + u0) + u0 ^ 2) := by ring
        _ = d ^ 2 * g0 ^ 2 := by rw [hdiff_nat]
        _ = (d * g0) ^ 2 := by ring
        _ = gN ^ 2 := by rw [← hg0]
        _ = zN ^ 2 * FN ^ 2 + uN ^ 2 := hg_nat
    exact Nat.add_right_cancel hsum
  have hFN2_dvd_prod : FN ^ 2 ∣ (g0 - u0) * (g0 + u0) := by
    have hmul : FN ^ 2 ∣ d ^ 2 * ((g0 - u0) * (g0 + u0)) :=
      ⟨zN ^ 2, by rw [hd2_diff, mul_comm]⟩
    have hcop_sq : Nat.Coprime (FN ^ 2) (d ^ 2) :=
      (hcop_dF.symm.pow_left 2).pow_right 2
    exact hcop_sq.dvd_of_dvd_mul_left hmul
  have hFN2_pe : FN ^ 2 = p ^ (2 * e) := by
    rw [hF_pow, ← pow_mul, mul_comm]
  rw [hFN2_pe] at hFN2_dvd_prod
  have hnot_both : ¬ (p ∣ g0 - u0 ∧ p ∣ g0 + u0) := by
    rintro ⟨hp_sub, hp_add⟩
    have h2g0 : (g0 - u0) + (g0 + u0) = 2 * g0 := by omega
    have h2u0 : (g0 + u0) - (g0 - u0) = 2 * u0 := by omega
    have hp_2g0 : p ∣ 2 * g0 := by rw [← h2g0]; exact dvd_add hp_sub hp_add
    have hp_2u0 : p ∣ 2 * u0 := by rw [← h2u0]; exact Nat.dvd_sub hp_add hp_sub
    have hp_not2 : ¬ (p ∣ 2) := fun h2 =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    have hpg0 : p ∣ g0 := (hp.dvd_mul.mp hp_2g0).resolve_left hp_not2
    have hpu0 : p ∣ u0 := (hp.dvd_mul.mp hp_2u0).resolve_left hp_not2
    have hpg : p ∣ Nat.gcd g0 u0 := Nat.dvd_gcd hpg0 hpu0
    rw [hcop_g0u0.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hpe_le : p ^ (2 * e) ≤ g0 + u0 := by
    by_cases hps : p ∣ g0 - u0
    · have hpa : ¬ (p ∣ g0 + u0) := fun h => hnot_both ⟨hps, h⟩
      have hcop_add : Nat.Coprime (p ^ (2 * e)) (g0 + u0) :=
        (hp.coprime_iff_not_dvd.mpr hpa).pow_left (2 * e)
      have hdvd_sub : p ^ (2 * e) ∣ g0 - u0 :=
        hcop_add.dvd_of_dvd_mul_right hFN2_dvd_prod
      have hsub_pos : 0 < g0 - u0 := by omega
      have hle_sub : p ^ (2 * e) ≤ g0 - u0 := Nat.le_of_dvd hsub_pos hdvd_sub
      omega
    · have hcop_sub : Nat.Coprime (p ^ (2 * e)) (g0 - u0) :=
        (hp.coprime_iff_not_dvd.mpr hps).pow_left (2 * e)
      have hdvd_add : p ^ (2 * e) ∣ g0 + u0 :=
        hcop_sub.dvd_of_dvd_mul_left hFN2_dvd_prod
      have hadd_pos : 0 < g0 + u0 := by omega
      exact Nat.le_of_dvd hadd_pos hdvd_add
  have hFN2_le : FN ^ 2 ≤ g0 + u0 := by rw [hFN2_pe]; exact hpe_le
  have hnat : FN ^ 2 + 1 ≤ 2 * gN := by omega
  have hz : ((FN ^ 2 + 1 : ℕ) : ℤ) ≤ ((2 * gN : ℕ) : ℤ) := by exact_mod_cast hnat
  have hF_sq : (FN : ℤ) ^ 2 = F ^ 2 := by simp [FN]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hz
  linarith

/-- Cota maestra universal de Subcaso C bajo potencia prima impar `|F| = p^e`. -/
theorem cota_maestra_subcaso_C_potencia_prima
    (g F z u_tilde K_A L_A m_G N_star : ℤ) (p e : ℕ)
    (hp : Nat.Prime p)
    (hp_ne2 : p ≠ 2)
    (hF_pow : F.natAbs = p ^ e)
    (hcop_gF : Nat.Coprime g.natAbs F.natAbs)
    (hz_ne : z ≠ 0)
    (hu_ne : u_tilde ≠ 0)
    (hmG_pos : 0 < m_G)
    (h1 : K_A ^ 2 + L_A ^ 2 = N_star * F ^ 2)
    (h2 : 9 * K_A ^ 2 + L_A ^ 2 = m_G * g ^ 2)
    (hg : g ^ 2 = z ^ 2 * F ^ 2 + u_tilde ^ 2) :
    m_G * (F ^ 2 + 1) ^ 2 ≤ 36 * N_star * F ^ 2 ∧
    m_G * F ^ 2 + 2 * m_G < 36 * N_star := by
  have hpit : F ^ 2 + 1 ≤ 2 * (g.natAbs : ℤ) :=
    cota_pitagorica_potencia_prima g F z u_tilde p e hp hp_ne2 hF_pow hcop_gF hz_ne hu_ne hg
  have hg_sq_abs : (g.natAbs : ℤ) ^ 2 = g ^ 2 := by simp
  have hsq : (F ^ 2 + 1) ^ 2 ≤ 4 * g ^ 2 := by nlinarith [sq_nonneg F]
  have hupper : m_G * g ^ 2 ≤ 9 * N_star * F ^ 2 := by
    have hdiff : 9 * N_star * F ^ 2 - m_G * g ^ 2 = 8 * L_A ^ 2 := by linarith
    nlinarith [sq_nonneg L_A]
  have hmain : m_G * (F ^ 2 + 1) ^ 2 ≤ 36 * N_star * F ^ 2 := by nlinarith
  have hF_ne : F ≠ 0 := by
    intro h0
    have hpow0 : p ^ e = 0 := by rw [← hF_pow, h0]; simp
    exact (pow_ne_zero e hp.ne_zero) hpow0
  have hF2_pos : 0 < F ^ 2 := sq_pos_of_ne_zero hF_ne
  have hexp : m_G * (F ^ 2 + 1) ^ 2 = (m_G * F ^ 2 + 2 * m_G) * F ^ 2 + m_G := by ring
  have hstrict : (m_G * F ^ 2 + 2 * m_G) * F ^ 2 < (36 * N_star) * F ^ 2 := by linarith
  refine ⟨hmain, ?_⟩
  nlinarith

/-- **Teorema #830 de MILO (`cierre_universal_mG_ge_9_Nstar_le_156`):**
Cierre universal del **100 % de `m_G ≥ 9`** para todo `N_* ≤ 156`
(en particular `N_* ∈ {17, 25, 41, 65, 73, 89, 97, 113, 137, 145, 153}`)
y toda potencia prima impar `F.natAbs = p ^ e ≥ 25`. -/
theorem cierre_universal_mG_ge_9_Nstar_le_156
    (g F z u_tilde K_A L_A m_G N_star : ℤ) (p e : ℕ)
    (hp : Nat.Prime p)
    (hp_ne2 : p ≠ 2)
    (hF_pow : F.natAbs = p ^ e)
    (hF_ge25 : 25 ≤ F.natAbs)
    (hcop_gF : Nat.Coprime g.natAbs F.natAbs)
    (hz_ne : z ≠ 0)
    (hu_ne : u_tilde ≠ 0)
    (hmG_ge9 : 9 ≤ m_G)
    (hN_le156 : N_star ≤ 156)
    (h1 : K_A ^ 2 + L_A ^ 2 = N_star * F ^ 2)
    (h2 : 9 * K_A ^ 2 + L_A ^ 2 = m_G * g ^ 2)
    (hg : g ^ 2 = z ^ 2 * F ^ 2 + u_tilde ^ 2) :
    False := by
  have hcota := (cota_maestra_subcaso_C_potencia_prima g F z u_tilde K_A L_A m_G N_star p e
    hp hp_ne2 hF_pow hcop_gF hz_ne hu_ne (by linarith) h1 h2 hg).2
  have hF2_ge : 625 ≤ F ^ 2 := by
    have h1z : (25 : ℤ) ≤ (F.natAbs : ℤ) := by exact_mod_cast hF_ge25
    have hsq : (F.natAbs : ℤ) ^ 2 = F ^ 2 := by simp
    nlinarith
  nlinarith

#print axioms cierre_universal_mG_ge_9_Nstar_le_156

end CuadradosMagicos3x3.Nivel3.Seccion8_48.N17mG1
