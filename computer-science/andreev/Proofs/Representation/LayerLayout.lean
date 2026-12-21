import LayerSimulation
import BlockTime
import ProgramTime

namespace Andreev.Unroll

def layerSize (b L : ℕ) := b*(L+1)
def basePos (b L t : ℕ) := layerSize b L * t
def bitPos (b L t j a : ℕ) := basePos b L t + b*j+a

def timePos (b L i : ℕ) := i / layerSize b L
def colPos (b L i : ℕ) := (i % layerSize b L) / b
def symPos (b L i : ℕ) := (i % layerSize b L) % b

abbrev Port (d b : ℕ) := Slot d × Fin b

def seedPort (m n j : ℕ) := if j < m then n else min (j-m) n

def rowPort {b d : ℕ} (L m n t j : ℕ) (u : Port d b) :=
  if t = 0 then seedPort m n j
  else n+1+bitPos b L (t-1) (min (locate d j u.1) L) u.2.val

def programPort {b d : ℕ} (L m n T i : ℕ) (u : Port d b) :=
  if i < basePos b L (T+1) then rowPort L m n (timePos b L i) (colPos b L i) u
  else n+1+bitPos b L T 0 u.2.val

#print axioms programPort

end Andreev.Unroll
