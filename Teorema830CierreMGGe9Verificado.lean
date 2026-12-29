import Mathlib.Tactic.NormNum.Prime
import Teorema830CierreMGGe9

namespace CuadradosMagicos3x3.Nivel3.Seccion8_48.N17mG1

/-!
# Verificación estructural y motores del Teorema #830 de MILO (`cierre_universal_mG_ge_9_Nstar_le_156`)

Contiene cuatro motores independientes y el Teorema Maestro:
1. `motor1_corolario_F_eq_p_pow_2k1_830`: especialización exacta al parámetro del Nivel 3
   `F = p ^ (2 * k1)` con `p ≥ 5` primo y `k1 ≥ 1`, cerrando automáticamente todo `m_G ≥ 9`
   y todo `N_* ≤ 156`.
2. `motor2_umbral_optimo_156_y_salto_F27_830`: optimalidad aritmética exacta del umbral `156`
   (`9 * 25^2 + 18 = 5643 > 5616 = 36 * 156`, mientras que en `N_* = 157` la cota maestra ya
   se invierte: `9 * (25^2 + 1)^2 = 3526884 < 3532500 = 36 * 157 * 25^2`), y extensión
   incondicional al umbral `N_* ≤ 182` para toda potencia prima impar `|F| ≥ 27`.
3. `motor3_agudeza_cota_pitagorica_830`: agudeza exacta de `F^2 + 1 ≤ 2 * |g|`, mostrando que
   para todo entero impar `F ≥ 3` la terna `(z = 1, u_tilde = (F^2 - 1)/2, g = (F^2 + 1)/2)`
   alcanza la igualdad exacta `2 * g = F^2 + 1`, junto con el testigo coprimo `F = 25, u_tilde = 312, g = 313`.
4. `motor4_necesidad_hipotesis_830`: necesidad estricta de la hipótesis `Nat.Coprime g.natAbs F.natAbs`
   y de `u_tilde ≠ 0` mediante testigos enteros explícitos que satisfacen todas las demás
   hipótesis del Teorema `#830` (incluido `F = 25 = 5^2`, `m_G = 9 ≥ 9`, `N_* = 25 ≤ 156`).
5. `teorema_830_maestro_cierre_mG_ge_9`: conjunción maestra del Teorema `#830` y los cuatro motores.
-/

/-- **Motor 1 (Corolario exacto de Nivel 3 para `F = p ^ (2 * k1)`):**
Cierra incondicionalmente el 100 % de `m_G ≥ 9` para todo `N_* ≤ 156` y todo `F = p ^ (2 * k1)`
con `p ≥ 5` primo y `k1 ≥ 1`. -/
theorem motor1_corolario_F_eq_p_pow_2k1_830
    (g z u_tilde K_A L_A m_G N_star : ℤ) (p k1 : ℕ)
    (hp : Nat.Prime p)
    (hp_ge5 : 5 ≤ p)
    (hk1_ge1 : 1 ≤ k1)
    (hcop_gF : Nat.Coprime g.natAbs (p ^ (2 * k1)))
    (hz_ne : z ≠ 0)
    (hu_ne : u_tilde ≠ 0)
    (hmG_ge9 : 9 ≤ m_G)
    (hN_le156 : N_star ≤ 156)
    (h1 : K_A ^ 2 + L_A ^ 2 = N_star * ((p ^ (2 * k1) : ℕ) : ℤ) ^ 2)
    (h2 : 9 * K_A ^ 2 + L_A ^ 2 = m_G * g ^ 2)
    (hg : g ^ 2 = z ^ 2 * ((p ^ (2 * k1) : ℕ) : ℤ) ^ 2 + u_tilde ^ 2) :
    False := by
  set F : ℤ := ((p ^ (2 * k1) : ℕ) : ℤ)
  have hF_pow : F.natAbs = p ^ (2 * k1) := by simp [F]
  have hp_ne2 : p ≠ 2 := by omega
  have hF_ge25 : 25 ≤ F.natAbs := by
    rw [hF_pow]
    have h1pow : 5 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge5 2
    have h2pow : p ^ 2 ≤ p ^ (2 * k1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  exact cierre_universal_mG_ge_9_Nstar_le_156 g F z u_tilde K_A L_A m_G N_star p (2 * k1)
    hp hp_ne2 hF_pow hF_ge25 (by rwa [hF_pow]) hz_ne hu_ne hmG_ge9 hN_le156 h1 h2 hg

/-- **Motor 2 (Optimalidad del umbral `156` y extensión a `N_* ≤ 182` para `|F| ≥ 27`):**
1. En `m_G = 9, F = 25`, el umbral `156` es óptimo para la cota maestra:
   `9 * 25^2 + 18 = 5643 > 5616 = 36 * 156`, pero en `N_* = 157` ya falla
   (`5643 < 5652 = 36 * 157` y `9 * (25^2 + 1)^2 = 3526884 < 3532500 = 36 * 157 * 25^2`).
2. Para la siguiente potencia prima impar `|F| = p ^ e ≥ 27`, el cierre universal se extiende
   incondicionalmente hasta `N_* ≤ 182` (`9 * 27^2 + 18 = 6579 > 6552 = 36 * 182`). -/
theorem motor2_umbral_optimo_156_y_salto_F27_830 :
    ((9 : ℤ) * 25 ^ 2 + 2 * 9 = 5643 ∧ (36 : ℤ) * 156 = 5616 ∧
      (36 : ℤ) * 157 = 5652 ∧
      (9 : ℤ) * (25 ^ 2 + 1) ^ 2 < 36 * 157 * 25 ^ 2) ∧
    (∀ (g F z u_tilde K_A L_A m_G N_star : ℤ) (p e : ℕ),
      Nat.Prime p → p ≠ 2 → F.natAbs = p ^ e → 27 ≤ F.natAbs →
      Nat.Coprime g.natAbs F.natAbs → z ≠ 0 → u_tilde ≠ 0 →
      9 ≤ m_G → N_star ≤ 182 →
      K_A ^ 2 + L_A ^ 2 = N_star * F ^ 2 →
      9 * K_A ^ 2 + L_A ^ 2 = m_G * g ^ 2 →
      g ^ 2 = z ^ 2 * F ^ 2 + u_tilde ^ 2 →
      False) := by
  refine ⟨by norm_num, ?_⟩
  intro g F z u_tilde K_A L_A m_G N_star p e hp hp2 hFp hF27 hcop hz hu hm9 hN182 h1 h2 hg
  have hcota := (cota_maestra_subcaso_C_potencia_prima g F z u_tilde K_A L_A m_G N_star p e
    hp hp2 hFp hcop hz hu (by linarith) h1 h2 hg).2
  have hF2_ge : 729 ≤ F ^ 2 := by
    have h1z : (27 : ℤ) ≤ (F.natAbs : ℤ) := by exact_mod_cast hF27
    have hsq : (F.natAbs : ℤ) ^ 2 = F ^ 2 := by simp
    nlinarith
  nlinarith

/-- **Motor 3 (Agudeza exacta de la cota pitagórica `F^2 + 1 ≤ 2 * |g|`):**
1. Para todo entero impar `F = 2 * k + 1` con `k ≥ 1`, eligiendo `u_tilde = 2 * k * (k + 1)`
   y `g = 2 * k * (k + 1) + 1`, se cumple exactamente `g^2 = 1^2 * F^2 + u_tilde^2` y
   `F^2 + 1 = 2 * g`.
2. Testigo concreto en `F = 25 = 5^2`: `313^2 = 1^2 * 25^2 + 312^2`, `25^2 + 1 = 2 * 313`
   y `Nat.Coprime 313 25`. -/
theorem motor3_agudeza_cota_pitagorica_830 :
    (∀ k : ℤ,
      let F := 2 * k + 1
      let u := 2 * k * (k + 1)
      let g := 2 * k * (k + 1) + 1
      g ^ 2 = 1 ^ 2 * F ^ 2 + u ^ 2 ∧ F ^ 2 + 1 = 2 * g) ∧
    ((313 : ℤ) ^ 2 = 1 ^ 2 * 25 ^ 2 + 312 ^ 2 ∧
      (25 : ℤ) ^ 2 + 1 = 2 * 313 ∧
      Nat.Coprime 313 25) := by
  refine ⟨?_, ⟨by norm_num, by norm_num, by decide⟩⟩
  intro k
  dsimp only
  constructor <;> ring

/-- **Motor 4 (Necesidad estricta de hipótesis con testigos explícitos):**
1. Sin `Nat.Coprime g.natAbs F.natAbs`, el teorema es falso: con `p = 5, e = 2, F = 25,
   z = 3, u_tilde = 100, g = 125, K_A = 125, L_A = 0, m_G = 9, N_star = 25`, se satisfacen
   todas las demás hipótesis (`25 ≤ |F|`, `z ≠ 0`, `u_tilde ≠ 0`, `9 ≤ m_G`, `N_* ≤ 156` y las
   tres ecuaciones diofánticas), pero `Nat.gcd 125 25 = 25`.
2. Sin `u_tilde ≠ 0`, la cota pitagórica falla: con `F = 25, z = 1, u_tilde = 0, g = 25`,
   `g^2 = z^2 * F^2 + u_tilde^2` y `2 * 25 = 50 < 626 = 25^2 + 1`. -/
theorem motor4_necesidad_hipotesis_830 :
    (Nat.Prime 5 ∧ (5 : ℕ) ≠ 2 ∧ (25 : ℤ).natAbs = 5 ^ 2 ∧ 25 ≤ (25 : ℤ).natAbs ∧
      (3 : ℤ) ≠ 0 ∧ (100 : ℤ) ≠ 0 ∧ (9 : ℤ) ≤ 9 ∧ (25 : ℤ) ≤ 156 ∧
      (125 : ℤ) ^ 2 + 0 ^ 2 = 25 * 25 ^ 2 ∧
      9 * (125 : ℤ) ^ 2 + 0 ^ 2 = 9 * 125 ^ 2 ∧
      (125 : ℤ) ^ 2 = 3 ^ 2 * 25 ^ 2 + 100 ^ 2 ∧
      Nat.gcd (125 : ℤ).natAbs (25 : ℤ).natAbs = 25) ∧
    ((25 : ℤ) ^ 2 = 1 ^ 2 * 25 ^ 2 + 0 ^ 2 ∧ 2 * (25 : ℤ) < 25 ^ 2 + 1) := by
  refine ⟨⟨by norm_num, by decide, by decide, by decide, by decide, by decide,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩,
    ⟨by norm_num, by norm_num⟩⟩

/-- **Teorema Maestro del Teorema #830 de MILO (`cierre_universal_mG_ge_9_Nstar_le_156`):**
Reúne el cierre universal `#830` junto con sus cuatro motores estructurales. -/
theorem teorema_830_maestro_cierre_mG_ge_9 :
    (∀ (g F z u_tilde K_A L_A m_G N_star : ℤ) (p e : ℕ),
      Nat.Prime p → p ≠ 2 → F.natAbs = p ^ e → 25 ≤ F.natAbs →
      Nat.Coprime g.natAbs F.natAbs → z ≠ 0 → u_tilde ≠ 0 →
      9 ≤ m_G → N_star ≤ 156 →
      K_A ^ 2 + L_A ^ 2 = N_star * F ^ 2 →
      9 * K_A ^ 2 + L_A ^ 2 = m_G * g ^ 2 →
      g ^ 2 = z ^ 2 * F ^ 2 + u_tilde ^ 2 →
      False) ∧
    (∀ (g z u_tilde K_A L_A m_G N_star : ℤ) (p k1 : ℕ),
      Nat.Prime p → 5 ≤ p → 1 ≤ k1 →
      Nat.Coprime g.natAbs (p ^ (2 * k1)) → z ≠ 0 → u_tilde ≠ 0 →
      9 ≤ m_G → N_star ≤ 156 →
      K_A ^ 2 + L_A ^ 2 = N_star * ((p ^ (2 * k1) : ℕ) : ℤ) ^ 2 →
      9 * K_A ^ 2 + L_A ^ 2 = m_G * g ^ 2 →
      g ^ 2 = z ^ 2 * ((p ^ (2 * k1) : ℕ) : ℤ) ^ 2 + u_tilde ^ 2 →
      False) ∧
    ((9 : ℤ) * 25 ^ 2 + 2 * 9 = 5643 ∧ (36 : ℤ) * 156 = 5616 ∧
      (36 : ℤ) * 157 = 5652 ∧
      (9 : ℤ) * (25 ^ 2 + 1) ^ 2 < 36 * 157 * 25 ^ 2) ∧
    ((313 : ℤ) ^ 2 = 1 ^ 2 * 25 ^ 2 + 312 ^ 2 ∧
      (25 : ℤ) ^ 2 + 1 = 2 * 313 ∧
      Nat.Coprime 313 25) ∧
    ((125 : ℤ) ^ 2 + 0 ^ 2 = 25 * 25 ^ 2 ∧
      9 * (125 : ℤ) ^ 2 + 0 ^ 2 = 9 * 125 ^ 2 ∧
      (125 : ℤ) ^ 2 = 3 ^ 2 * 25 ^ 2 + 100 ^ 2 ∧
      Nat.gcd (125 : ℤ).natAbs (25 : ℤ).natAbs = 25) :=
  ⟨cierre_universal_mG_ge_9_Nstar_le_156,
   motor1_corolario_F_eq_p_pow_2k1_830,
   motor2_umbral_optimo_156_y_salto_F27_830.1,
   motor3_agudeza_cota_pitagorica_830.2,
   ⟨motor4_necesidad_hipotesis_830.1.2.2.2.2.2.2.2.2.1,
    motor4_necesidad_hipotesis_830.1.2.2.2.2.2.2.2.2.2.1,
    motor4_necesidad_hipotesis_830.1.2.2.2.2.2.2.2.2.2.2.1,
    motor4_necesidad_hipotesis_830.1.2.2.2.2.2.2.2.2.2.2.2⟩⟩

#print axioms cierre_universal_mG_ge_9_Nstar_le_156
#print axioms motor1_corolario_F_eq_p_pow_2k1_830
#print axioms motor2_umbral_optimo_156_y_salto_F27_830
#print axioms motor3_agudeza_cota_pitagorica_830
#print axioms motor4_necesidad_hipotesis_830
#print axioms teorema_830_maestro_cierre_mG_ge_9

end CuadradosMagicos3x3.Nivel3.Seccion8_48.N17mG1
