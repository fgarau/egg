{-
  Demostración en Agda (HoTT-style) de que n(n+1) es siempre par.

  Ejercicio propuesto por Leandro en Slack.

  La idea: demostrar por inducción que para todo n : ℕ,
  existe k : ℕ tal que n * (n + 1) ≡ 2 * k
-}

module n-times-succ-n-even where

-- ============================================
-- Definiciones básicas
-- ============================================

-- Números naturales
data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

{-# BUILTIN NATURAL ℕ #-}

-- Suma
_+_ : ℕ → ℕ → ℕ
zero    + n = n
(suc m) + n = suc (m + n)

-- Multiplicación
_*_ : ℕ → ℕ → ℕ
zero    * n = zero
(suc m) * n = n + (m * n)

infixl 6 _+_
infixl 7 _*_

-- ============================================
-- Igualdad proposicional (identidad en HoTT)
-- ============================================

data _≡_ {A : Set} : A → A → Set where
  refl : {x : A} → x ≡ x

infix 4 _≡_

{-# BUILTIN EQUALITY _≡_ #-}

-- Simetría: un camino puede recorrerse en ambas direcciones
sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

-- Transitividad: los caminos se pueden componer
trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl refl = refl

-- Congruencia: las funciones preservan caminos
cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

-- Sintaxis para cadenas de igualdades
_≡⟨_⟩_ : {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : {A : Set} (x : A) → x ≡ x
x ∎ = refl

infixr 2 _≡⟨_⟩_
infix  3 _∎

-- ============================================
-- Tipo Σ (par dependiente) - fundamental en HoTT
-- ============================================

-- En HoTT, Σ representa "existe". Un habitante de Σ A B
-- es un par (a, b) donde a : A y b : B a
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

open Σ public

-- Sintaxis más legible
∃ : {A : Set} → (A → Set) → Set
∃ {A} B = Σ A B

syntax ∃ (λ x → B) = ∃[ x ] B

-- ============================================
-- Definición de "ser par"
-- ============================================

-- n es par si existe k tal que n = 2 * k
isPar : ℕ → Set
isPar n = ∃[ k ] (n ≡ 2 * k)

-- ============================================
-- Lemas aritméticos necesarios
-- ============================================

-- 0 + n = n (por definición)
-- n + 0 = n (necesita demostración)
+-identityʳ : (n : ℕ) → n + 0 ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

-- suc m + n = suc (m + n) (por definición)
-- m + suc n = suc (m + n) (necesita demostración)
+-suc : (m n : ℕ) → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

-- Conmutatividad de la suma
+-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n =
  suc m + n     ≡⟨ refl ⟩
  suc (m + n)   ≡⟨ cong suc (+-comm m n) ⟩
  suc (n + m)   ≡⟨ sym (+-suc n m) ⟩
  n + suc m     ∎

-- Asociatividad de la suma
+-assoc : (m n p : ℕ) → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

-- Distributividad: (m + n) * p = m * p + n * p
*-distribʳ : (m n p : ℕ) → (m + n) * p ≡ m * p + n * p
*-distribʳ zero    n p = refl
*-distribʳ (suc m) n p =
  (suc m + n) * p       ≡⟨ refl ⟩
  p + (m + n) * p       ≡⟨ cong (p +_) (*-distribʳ m n p) ⟩
  p + (m * p + n * p)   ≡⟨ sym (+-assoc p (m * p) (n * p)) ⟩
  (p + m * p) + n * p   ≡⟨ refl ⟩
  suc m * p + n * p     ∎

-- 0 * n = 0 (por definición)
-- n * 0 = 0 (necesita demostración)
*-zeroʳ : (n : ℕ) → n * 0 ≡ 0
*-zeroʳ zero    = refl
*-zeroʳ (suc n) = *-zeroʳ n

-- n * suc m = n + n * m
*-suc : (n m : ℕ) → n * suc m ≡ n + n * m
*-suc zero    m = refl
*-suc (suc n) m =
  suc n * suc m           ≡⟨ refl ⟩
  suc m + n * suc m       ≡⟨ cong (suc m +_) (*-suc n m) ⟩
  suc m + (n + n * m)     ≡⟨ refl ⟩
  suc (m + (n + n * m))   ≡⟨ cong suc (sym (+-assoc m n (n * m))) ⟩
  suc ((m + n) + n * m)   ≡⟨ cong (λ x → suc (x + n * m)) (+-comm m n) ⟩
  suc ((n + m) + n * m)   ≡⟨ cong suc (+-assoc n m (n * m)) ⟩
  suc (n + (m + n * m))   ≡⟨ refl ⟩
  suc n + suc n * m       ∎

-- Conmutatividad de la multiplicación
*-comm : (m n : ℕ) → m * n ≡ n * m
*-comm zero    n = sym (*-zeroʳ n)
*-comm (suc m) n =
  suc m * n   ≡⟨ refl ⟩
  n + m * n   ≡⟨ cong (n +_) (*-comm m n) ⟩
  n + n * m   ≡⟨ sym (*-suc n m) ⟩
  n * suc m   ∎

-- ============================================
-- El teorema principal
-- ============================================

{-
  Teorema: Para todo n : ℕ, n * (n + 1) es par.

  Demostración por inducción:

  Caso base (n = 0):
    0 * 1 = 0 = 2 * 0  ✓

  Paso inductivo:
    Hipótesis: n * (n + 1) = 2 * k para algún k
    Queremos: (n + 1) * (n + 2) = 2 * m para algún m

    (n + 1) * (n + 2)
      = (n + 1) * n + (n + 1) * 2      [distributividad]
      = n * (n + 1) + 2 * (n + 1)      [conmutatividad]
      = 2 * k + 2 * (n + 1)            [hipótesis]
      = 2 * (k + (n + 1))              [factor común]

    Entonces m = k + n + 1  ✓
-}

-- Lema auxiliar: 2 * a + 2 * b = 2 * (a + b)
factor-2 : (a b : ℕ) → 2 * a + 2 * b ≡ 2 * (a + b)
factor-2 a b = sym (*-distribʳ 2 a b)

-- Lema: (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1)
expansion : (n : ℕ) → (n + 1) * (n + 2) ≡ n * (n + 1) + 2 * (n + 1)
expansion n =
  (n + 1) * (n + 2)                 ≡⟨ *-distribʳ n 1 (n + 2) ⟩
  n * (n + 2) + 1 * (n + 2)         ≡⟨ refl ⟩
  n * (n + 2) + (n + 2)             ≡⟨ cong (n * (n + 2) +_) (+-comm n 2) ⟩
  n * (n + 2) + (2 + n)             ≡⟨ cong (λ x → n * x + (2 + n)) (+-comm n 2) ⟩
  n * (2 + n) + (2 + n)             ≡⟨ cong (_+ (2 + n)) (*-suc n (1 + n)) ⟩
  (n + n * (1 + n)) + (2 + n)       ≡⟨ cong (λ x → (n + n * x) + (2 + n)) (+-comm 1 n) ⟩
  (n + n * (n + 1)) + (2 + n)       ≡⟨ cong (_+ (2 + n)) (+-comm n (n * (n + 1))) ⟩
  (n * (n + 1) + n) + (2 + n)       ≡⟨ +-assoc (n * (n + 1)) n (2 + n) ⟩
  n * (n + 1) + (n + (2 + n))       ≡⟨ cong (n * (n + 1) +_) (sym (+-assoc n 2 n)) ⟩
  n * (n + 1) + ((n + 2) + n)       ≡⟨ cong (λ x → n * (n + 1) + (x + n)) (+-comm n 2) ⟩
  n * (n + 1) + ((2 + n) + n)       ≡⟨ cong (n * (n + 1) +_) (+-assoc 2 n n) ⟩
  n * (n + 1) + (2 + (n + n))       ≡⟨ cong (λ x → n * (n + 1) + (2 + x)) (sym (+-identityʳ n) ) ⟩
  n * (n + 1) + (2 + (n + (n + 0))) ≡⟨ cong (λ x → n * (n + 1) + x) (sym (*-suc 2 n)) ⟩
  n * (n + 1) + 2 * (n + 1)         ∎

-- El teorema principal
n*sucn-isPar : (n : ℕ) → isPar (n * (n + 1))
n*sucn-isPar zero = 0 , refl
n*sucn-isPar (suc n) =
  let
    -- Hipótesis inductiva: n * (n + 1) es par
    (k , p) = n*sucn-isPar n

    -- Queremos probar: (n + 1) * (n + 2) es par
    -- Construimos el testigo: k + (n + 1)
    m : ℕ
    m = k + (n + 1)

    -- La demostración
    proof : (n + 1) * (n + 2) ≡ 2 * m
    proof =
      (n + 1) * (n + 2)           ≡⟨ expansion n ⟩
      n * (n + 1) + 2 * (n + 1)   ≡⟨ cong (_+ 2 * (n + 1)) p ⟩
      2 * k + 2 * (n + 1)         ≡⟨ factor-2 k (n + 1) ⟩
      2 * (k + (n + 1))           ≡⟨ refl ⟩
      2 * m                       ∎
  in
    m , proof

-- ============================================
-- Verificación: algunos ejemplos concretos
-- ============================================

-- 0 * 1 = 0 es par (testigo: 0)
ejemplo-0 : isPar (0 * 1)
ejemplo-0 = n*sucn-isPar 0

-- 1 * 2 = 2 es par (testigo: 1)
ejemplo-1 : isPar (1 * 2)
ejemplo-1 = n*sucn-isPar 1

-- 2 * 3 = 6 es par (testigo: 3)
ejemplo-2 : isPar (2 * 3)
ejemplo-2 = n*sucn-isPar 2

-- 3 * 4 = 12 es par (testigo: 6)
ejemplo-3 : isPar (3 * 4)
ejemplo-3 = n*sucn-isPar 3

-- 10 * 11 = 110 es par (testigo: 55)
ejemplo-10 : isPar (10 * 11)
ejemplo-10 = n*sucn-isPar 10
