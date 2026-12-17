/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_TheThreeCommandWideTable
title: A finite table for the first output sign with changes of input and rotations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The wider low and high operations, rotation of the output signs, and held start.
statement: The table gives a proposed closed set of 144 states and 68 labels for predicting the first sign. The theorem file checks the transitions on the specified wider drawing.
-/
import Definitions.Def_APFSeeker_TheSamePairTurnOnTheSecondSettlingLaw

set_option autoImplicit false

namespace Seeker.Sign189.WideTable

def mask (i : Fin 144) : ℕ :=
  if i.val < 72 then
    if i.val < 36 then
      if i.val < 18 then
        if i.val < 9 then
          if i.val < 4 then
            if i.val < 1 then 73 else if i.val < 2 then 72 else if i.val < 3 then 201 else 91
          else
            if i.val < 6 then
              if i.val < 5 then 74 else 200
            else
              if i.val < 7 then 9 else if i.val < 8 then 8 else 193
        else
          if i.val < 13 then
            if i.val < 10 then 0 else if i.val < 11 then 219 else if i.val < 12 then 26 else 10
          else
            if i.val < 15 then
              if i.val < 14 then 202 else 27
            else
              if i.val < 16 then 192 else if i.val < 17 then 137 else 136
      else
        if i.val < 27 then
          if i.val < 22 then
            if i.val < 19 then 41 else if i.val < 20 then 40 else if i.val < 21 then 65 else 255
          else
            if i.val < 24 then
              if i.val < 23 then 238 else 211
            else
              if i.val < 25 then 146 else if i.val < 26 then 130 else 154
        else
          if i.val < 31 then
            if i.val < 28 then 138 else if i.val < 29 then 194 else if i.val < 30 then 155 else 63
          else
            if i.val < 33 then
              if i.val < 32 then 46 else 64
            else
              if i.val < 34 then 129 else if i.val < 35 then 128 else 169
    else
      if i.val < 54 then
        if i.val < 45 then
          if i.val < 40 then
            if i.val < 37 then 75 else if i.val < 38 then 168 else if i.val < 39 then 105 else 104
          else
            if i.val < 42 then
              if i.val < 41 then 247 else 230
            else
              if i.val < 43 then 83 else if i.val < 44 then 150 else 134
        else
          if i.val < 49 then
            if i.val < 46 then 18 else if i.val < 47 then 190 else if i.val < 48 then 174 else 2
          else
            if i.val < 51 then
              if i.val < 50 then 62 else 66
            else
              if i.val < 52 then 147 else if i.val < 53 then 191 else 127
      else
        if i.val < 63 then
          if i.val < 58 then
            if i.val < 55 then 110 else if i.val < 56 then 1 else if i.val < 57 then 161 else 203
          else
            if i.val < 60 then
              if i.val < 59 then 11 else 160
            else
              if i.val < 61 then 233 else if i.val < 62 then 232 else 119
        else
          if i.val < 67 then
            if i.val < 64 then 36 else if i.val < 65 then 102 else if i.val < 66 then 148 else 132
          else
            if i.val < 69 then
              if i.val < 68 then 22 else 180
            else
              if i.val < 70 then 164 else if i.val < 71 then 6 else 182
  else
    if i.val < 108 then
      if i.val < 90 then
        if i.val < 81 then
          if i.val < 76 then
            if i.val < 73 then 166 else if i.val < 74 then 19 else if i.val < 75 then 183 else 33
          else
            if i.val < 78 then
              if i.val < 77 then 195 else 139
            else
              if i.val < 79 then 47 else if i.val < 80 then 32 else 225
        else
          if i.val < 85 then
            if i.val < 82 then 224 else if i.val < 83 then 101 else if i.val < 84 then 100 else 44
          else
            if i.val < 87 then
              if i.val < 86 then 20 else 181
            else
              if i.val < 88 then 4 else if i.val < 89 then 30 else 52
      else
        if i.val < 99 then
          if i.val < 94 then
            if i.val < 91 then 37 else if i.val < 92 then 14 else if i.val < 93 then 54 else 38
          else
            if i.val < 96 then
              if i.val < 95 then 55 else 67
            else
              if i.val < 97 then 131 else if i.val < 98 then 175 else 111
        else
          if i.val < 103 then
            if i.val < 100 then 97 else if i.val < 101 then 96 else if i.val < 102 then 109 else 108
          else
            if i.val < 105 then
              if i.val < 104 then 172 else 28
            else
              if i.val < 106 then 53 else if i.val < 107 then 245 else 228
    else
      if i.val < 126 then
        if i.val < 117 then
          if i.val < 112 then
            if i.val < 109 then 12 else if i.val < 110 then 144 else if i.val < 111 then 158 else 60
          else
            if i.val < 114 then
              if i.val < 113 then 45 else 142
            else
              if i.val < 115 then 3 else if i.val < 116 then 167 else 239
        else
          if i.val < 121 then
            if i.val < 118 then 237 else if i.val < 119 then 236 else if i.val < 120 then 156 else 61
          else
            if i.val < 123 then
              if i.val < 122 then 117 else 209
            else
              if i.val < 124 then 140 else if i.val < 125 then 16 else 188
      else
        if i.val < 135 then
          if i.val < 130 then
            if i.val < 127 then 173 else if i.val < 128 then 39 else if i.val < 129 then 231 else 229
          else
            if i.val < 132 then
              if i.val < 131 then 189 else 125
            else
              if i.val < 133 then 81 else if i.val < 134 then 145 else 24
        else
          if i.val < 139 then
            if i.val < 136 then 165 else if i.val < 137 then 103 else if i.val < 138 then 253 else 89
          else
            if i.val < 141 then
              if i.val < 140 then 17 else 152
            else
              if i.val < 142 then 217 else if i.val < 143 then 25 else 153

def low (i : Fin 144) : Fin 144 :=
  if i.val < 72 then
    if i.val < 36 then
      if i.val < 18 then
        if i.val < 9 then
          if i.val < 4 then
            if i.val < 1 then 0 else if i.val < 2 then 3 else if i.val < 3 then 6 else 9
          else
            if i.val < 6 then
              if i.val < 5 then 11 else 14
            else
              if i.val < 7 then 0 else if i.val < 8 then 10 else 18
        else
          if i.val < 13 then
            if i.val < 10 then 21 else if i.val < 11 then 9 else if i.val < 12 then 24 else 26
          else
            if i.val < 15 then
              if i.val < 14 then 11 else 9
            else
              if i.val < 16 then 30 else if i.val < 17 then 6 else 29
      else
        if i.val < 27 then
          if i.val < 22 then
            if i.val < 19 then 0 else if i.val < 20 then 36 else if i.val < 21 then 38 else 9
          else
            if i.val < 24 then
              if i.val < 23 then 9 else 9
            else
              if i.val < 25 then 43 else if i.val < 26 then 46 else 24
        else
          if i.val < 31 then
            if i.val < 28 then 26 else if i.val < 29 then 49 else if i.val < 30 then 9 else 9
          else
            if i.val < 33 then
              if i.val < 32 then 9 else 53
            else
              if i.val < 34 then 18 else if i.val < 35 then 52 else 6
    else
      if i.val < 54 then
        if i.val < 45 then
          if i.val < 40 then
            if i.val < 37 then 7 else if i.val < 38 then 58 else if i.val < 39 then 0 else 36
          else
            if i.val < 42 then
              if i.val < 41 then 9 else 63
            else
              if i.val < 43 then 9 else if i.val < 44 then 65 else 68
        else
          if i.val < 49 then
            if i.val < 46 then 43 else if i.val < 47 then 9 else if i.val < 48 then 9 else 46
          else
            if i.val < 51 then
              if i.val < 50 then 9 else 49
            else
              if i.val < 52 then 9 else if i.val < 53 then 9 else 9
      else
        if i.val < 63 then
          if i.val < 58 then
            if i.val < 55 then 9 else if i.val < 56 then 38 else if i.val < 57 then 18 else 7
          else
            if i.val < 60 then
              if i.val < 59 then 7 else 78
            else
              if i.val < 61 then 6 else if i.val < 62 then 58 else 9
        else
          if i.val < 67 then
            if i.val < 64 then 82 else if i.val < 65 then 63 else if i.val < 66 then 65 else 86
          else
            if i.val < 69 then
              if i.val < 68 then 65 else 87
            else
              if i.val < 70 then 90 else if i.val < 71 then 68 else 87
  else
    if i.val < 108 then
      if i.val < 90 then
        if i.val < 81 then
          if i.val < 76 then
            if i.val < 73 then 63 else if i.val < 74 then 9 else if i.val < 75 then 9 else 38
          else
            if i.val < 78 then
              if i.val < 77 then 19 else 7
            else
              if i.val < 79 then 9 else if i.val < 80 then 98 else 18
        else
          if i.val < 85 then
            if i.val < 82 then 78 else if i.val < 83 then 99 else if i.val < 84 then 82 else 20
          else
            if i.val < 87 then
              if i.val < 86 then 65 else 9
            else
              if i.val < 88 then 106 else if i.val < 89 then 109 else 87
      else
        if i.val < 99 then
          if i.val < 94 then
            if i.val < 91 then 99 else if i.val < 92 then 109 else if i.val < 93 then 87 else 63
          else
            if i.val < 96 then
              if i.val < 95 then 9 else 19
            else
              if i.val < 97 then 19 else if i.val < 98 then 9 else 9
        else
          if i.val < 103 then
            if i.val < 100 then 38 else if i.val < 101 then 98 else if i.val < 102 then 20 else 20
          else
            if i.val < 105 then
              if i.val < 104 then 55 else 109
            else
              if i.val < 106 then 9 else if i.val < 107 then 9 else 90
    else
      if i.val < 126 then
        if i.val < 117 then
          if i.val < 112 then
            if i.val < 109 then 122 else if i.val < 110 then 43 else if i.val < 111 then 109 else 9
          else
            if i.val < 114 then
              if i.val < 113 then 20 else 109
            else
              if i.val < 115 then 19 else if i.val < 116 then 79 else 9
        else
          if i.val < 121 then
            if i.val < 118 then 55 else if i.val < 119 then 55 else if i.val < 120 then 109 else 9
          else
            if i.val < 123 then
              if i.val < 122 then 9 else 9
            else
              if i.val < 124 then 133 else if i.val < 125 then 43 else 9
      else
        if i.val < 135 then
          if i.val < 130 then
            if i.val < 127 then 55 else if i.val < 128 then 79 else if i.val < 129 then 79 else 75
          else
            if i.val < 132 then
              if i.val < 131 then 9 else 9
            else
              if i.val < 133 then 9 else if i.val < 134 then 9 else 24
        else
          if i.val < 139 then
            if i.val < 136 then 75 else if i.val < 137 then 79 else if i.val < 138 then 9 else 9
          else
            if i.val < 141 then
              if i.val < 140 then 9 else 24
            else
              if i.val < 142 then 9 else if i.val < 143 then 9 else 9

def high (i : Fin 144) : Fin 144 :=
  if i.val < 72 then
    if i.val < 36 then
      if i.val < 18 then
        if i.val < 9 then
          if i.val < 4 then
            if i.val < 1 then 1 else if i.val < 2 then 4 else if i.val < 3 then 7 else 9
          else
            if i.val < 6 then
              if i.val < 5 then 12 else 12
            else
              if i.val < 7 then 1 else if i.val < 8 then 13 else 19
        else
          if i.val < 13 then
            if i.val < 10 then 22 else if i.val < 11 then 9 else if i.val < 12 then 25 else 27
          else
            if i.val < 15 then
              if i.val < 14 then 12 else 9
            else
              if i.val < 16 then 31 else if i.val < 17 then 7 else 27
      else
        if i.val < 27 then
          if i.val < 22 then
            if i.val < 19 then 1 else if i.val < 20 then 4 else if i.val < 21 then 39 else 9
          else
            if i.val < 24 then
              if i.val < 23 then 9 else 9
            else
              if i.val < 25 then 44 else if i.val < 26 then 47 else 25
        else
          if i.val < 31 then
            if i.val < 28 then 27 else if i.val < 29 then 31 else if i.val < 30 then 9 else 9
          else
            if i.val < 33 then
              if i.val < 32 then 9 else 54
            else
              if i.val < 34 then 19 else if i.val < 35 then 47 else 7
    else
      if i.val < 54 then
        if i.val < 45 then
          if i.val < 40 then
            if i.val < 37 then 7 else if i.val < 38 then 12 else if i.val < 39 then 1 else 4
          else
            if i.val < 42 then
              if i.val < 41 then 9 else 63
            else
              if i.val < 43 then 9 else if i.val < 44 then 66 else 69
        else
          if i.val < 49 then
            if i.val < 46 then 44 else if i.val < 47 then 9 else if i.val < 48 then 9 else 47
          else
            if i.val < 51 then
              if i.val < 50 then 9 else 31
            else
              if i.val < 52 then 9 else if i.val < 53 then 9 else 9
      else
        if i.val < 63 then
          if i.val < 58 then
            if i.val < 55 then 9 else if i.val < 56 then 39 else if i.val < 57 then 19 else 7
          else
            if i.val < 60 then
              if i.val < 59 then 7 else 31
            else
              if i.val < 61 then 7 else if i.val < 62 then 12 else 9
        else
          if i.val < 67 then
            if i.val < 64 then 83 else if i.val < 65 then 63 else if i.val < 66 then 66 else 69
          else
            if i.val < 69 then
              if i.val < 68 then 66 else 87
            else
              if i.val < 70 then 63 else if i.val < 71 then 69 else 87
  else
    if i.val < 108 then
      if i.val < 90 then
        if i.val < 81 then
          if i.val < 76 then
            if i.val < 73 then 63 else if i.val < 74 then 9 else if i.val < 75 then 9 else 39
          else
            if i.val < 78 then
              if i.val < 77 then 19 else 7
            else
              if i.val < 79 then 9 else if i.val < 80 then 54 else 19
        else
          if i.val < 85 then
            if i.val < 82 then 31 else if i.val < 83 then 100 else if i.val < 84 then 83 else 32
          else
            if i.val < 87 then
              if i.val < 86 then 66 else 9
            else
              if i.val < 88 then 107 else if i.val < 89 then 34 else 87
      else
        if i.val < 99 then
          if i.val < 94 then
            if i.val < 91 then 100 else if i.val < 92 then 34 else if i.val < 93 then 87 else 63
          else
            if i.val < 96 then
              if i.val < 95 then 9 else 19
            else
              if i.val < 97 then 19 else if i.val < 98 then 9 else 9
        else
          if i.val < 103 then
            if i.val < 100 then 39 else if i.val < 101 then 54 else if i.val < 102 then 32 else 32
          else
            if i.val < 105 then
              if i.val < 104 then 9 else 34
            else
              if i.val < 106 then 9 else if i.val < 107 then 9 else 63
    else
      if i.val < 126 then
        if i.val < 117 then
          if i.val < 112 then
            if i.val < 109 then 15 else if i.val < 110 then 44 else if i.val < 111 then 34 else 9
          else
            if i.val < 114 then
              if i.val < 113 then 32 else 34
            else
              if i.val < 115 then 19 else if i.val < 116 then 79 else 9
        else
          if i.val < 121 then
            if i.val < 118 then 9 else if i.val < 119 then 9 else if i.val < 120 then 34 else 9
          else
            if i.val < 123 then
              if i.val < 122 then 9 else 9
            else
              if i.val < 124 then 34 else if i.val < 125 then 44 else 9
      else
        if i.val < 135 then
          if i.val < 130 then
            if i.val < 127 then 9 else if i.val < 128 then 79 else if i.val < 129 then 79 else 79
          else
            if i.val < 132 then
              if i.val < 131 then 9 else 9
            else
              if i.val < 133 then 9 else if i.val < 134 then 9 else 25
        else
          if i.val < 139 then
            if i.val < 136 then 79 else if i.val < 137 then 79 else if i.val < 138 then 9 else 9
          else
            if i.val < 141 then
              if i.val < 140 then 9 else 25
            else
              if i.val < 142 then 9 else if i.val < 143 then 9 else 9

def turn (i : Fin 144) : Fin 144 :=
  if i.val < 72 then
    if i.val < 36 then
      if i.val < 18 then
        if i.val < 9 then
          if i.val < 4 then
            if i.val < 1 then 2 else if i.val < 2 then 5 else if i.val < 3 then 8 else 10
          else
            if i.val < 6 then
              if i.val < 5 then 13 else 15
            else
              if i.val < 7 then 16 else if i.val < 8 then 17 else 20
        else
          if i.val < 13 then
            if i.val < 10 then 7 else if i.val < 11 then 23 else if i.val < 12 then 26 else 27
          else
            if i.val < 15 then
              if i.val < 14 then 28 else 29
            else
              if i.val < 16 then 32 else if i.val < 17 then 33 else 34
      else
        if i.val < 27 then
          if i.val < 22 then
            if i.val < 19 then 35 else if i.val < 20 then 37 else if i.val < 21 then 0 else 40
          else
            if i.val < 24 then
              if i.val < 23 then 41 else 42
            else
              if i.val < 25 then 45 else if i.val < 26 then 48 else 24
        else
          if i.val < 31 then
            if i.val < 28 then 25 else if i.val < 29 then 50 else if i.val < 30 then 51 else 52
          else
            if i.val < 33 then
              if i.val < 32 then 47 else 1
            else
              if i.val < 34 then 55 else if i.val < 35 then 9 else 56
    else
      if i.val < 54 then
        if i.val < 45 then
          if i.val < 40 then
            if i.val < 37 then 57 else if i.val < 38 then 59 else if i.val < 39 then 60 else 61
          else
            if i.val < 42 then
              if i.val < 41 then 62 else 64
            else
              if i.val < 43 then 3 else if i.val < 44 then 67 else 70
        else
          if i.val < 49 then
            if i.val < 46 then 11 else if i.val < 47 then 71 else if i.val < 48 then 72 else 12
          else
            if i.val < 51 then
              if i.val < 50 then 46 else 4
            else
              if i.val < 52 then 73 else if i.val < 53 then 74 else 21
      else
        if i.val < 63 then
          if i.val < 58 then
            if i.val < 55 then 22 else if i.val < 56 then 6 else if i.val < 57 then 75 else 76
          else
            if i.val < 60 then
              if i.val < 59 then 77 else 79
            else
              if i.val < 61 then 80 else if i.val < 62 then 81 else 53
        else
          if i.val < 67 then
            if i.val < 64 then 84 else if i.val < 65 then 54 else if i.val < 66 then 85 else 87
          else
            if i.val < 69 then
              if i.val < 68 then 88 else 89
            else
              if i.val < 70 then 63 else if i.val < 71 then 91 else 92
  else
    if i.val < 108 then
      if i.val < 90 then
        if i.val < 81 then
          if i.val < 76 then
            if i.val < 73 then 93 else if i.val < 74 then 14 else if i.val < 75 then 94 else 18
          else
            if i.val < 78 then
              if i.val < 77 then 95 else 96
            else
              if i.val < 79 then 97 else if i.val < 80 then 19 else 99
        else
          if i.val < 85 then
            if i.val < 82 then 100 else if i.val < 83 then 101 else if i.val < 84 then 102 else 103
          else
            if i.val < 87 then
              if i.val < 86 then 104 else 105
            else
              if i.val < 88 then 108 else if i.val < 89 then 110 else 111
      else
        if i.val < 99 then
          if i.val < 94 then
            if i.val < 91 then 112 else if i.val < 92 then 113 else if i.val < 93 then 49 else 31
          else
            if i.val < 96 then
              if i.val < 95 then 30 else 36
            else
              if i.val < 97 then 114 else if i.val < 98 then 115 else 116
        else
          if i.val < 103 then
            if i.val < 100 then 38 else if i.val < 101 then 39 else if i.val < 102 then 117 else 118
          else
            if i.val < 105 then
              if i.val < 104 then 69 else 119
            else
              if i.val < 106 then 120 else if i.val < 107 then 121 else 83
    else
      if i.val < 126 then
        if i.val < 117 then
          if i.val < 112 then
            if i.val < 109 then 123 else if i.val < 110 then 124 else if i.val < 111 then 43 else 125
          else
            if i.val < 114 then
              if i.val < 113 then 126 else 44
            else
              if i.val < 115 then 58 else if i.val < 116 then 127 else 128
        else
          if i.val < 121 then
            if i.val < 118 then 129 else if i.val < 119 then 107 else if i.val < 120 then 65 else 130
          else
            if i.val < 123 then
              if i.val < 122 then 131 else 132
            else
              if i.val < 124 then 66 else if i.val < 125 then 134 else 68
      else
        if i.val < 135 then
          if i.val < 130 then
            if i.val < 127 then 135 else if i.val < 128 then 78 else if i.val < 129 then 136 else 82
          else
            if i.val < 132 then
              if i.val < 131 then 86 else 137
            else
              if i.val < 133 then 138 else if i.val < 134 then 139 else 140
        else
          if i.val < 139 then
            if i.val < 136 then 90 else if i.val < 137 then 98 else if i.val < 138 then 106 else 141
          else
            if i.val < 141 then
              if i.val < 140 then 142 else 109
            else
              if i.val < 142 then 122 else if i.val < 143 then 143 else 133

def tag (i : Fin 144) : Fin 68 :=
  if i.val < 72 then
    if i.val < 36 then
      if i.val < 18 then
        if i.val < 9 then
          if i.val < 4 then
            if i.val < 1 then 0 else if i.val < 2 then 1 else if i.val < 3 then 2 else 3
          else
            if i.val < 6 then
              if i.val < 5 then 4 else 5
            else
              if i.val < 7 then 0 else if i.val < 8 then 6 else 7
        else
          if i.val < 13 then
            if i.val < 10 then 8 else if i.val < 11 then 9 else if i.val < 12 then 10 else 11
          else
            if i.val < 15 then
              if i.val < 14 then 12 else 3
            else
              if i.val < 16 then 13 else if i.val < 17 then 2 else 14
      else
        if i.val < 27 then
          if i.val < 22 then
            if i.val < 19 then 0 else if i.val < 20 then 15 else if i.val < 21 then 16 else 9
          else
            if i.val < 24 then
              if i.val < 23 then 17 else 18
            else
              if i.val < 25 then 19 else if i.val < 26 then 20 else 21
        else
          if i.val < 31 then
            if i.val < 28 then 22 else if i.val < 29 then 23 else if i.val < 30 then 9 else 3
          else
            if i.val < 33 then
              if i.val < 32 then 24 else 25
            else
              if i.val < 34 then 7 else if i.val < 35 then 26 else 2
    else
      if i.val < 54 then
        if i.val < 45 then
          if i.val < 40 then
            if i.val < 37 then 27 else if i.val < 38 then 28 else if i.val < 39 then 0 else 15
          else
            if i.val < 42 then
              if i.val < 41 then 18 else 29
            else
              if i.val < 43 then 30 else if i.val < 44 then 31 else 32
        else
          if i.val < 49 then
            if i.val < 46 then 33 else if i.val < 47 then 34 else if i.val < 48 then 17 else 35
          else
            if i.val < 51 then
              if i.val < 50 then 36 else 37
            else
              if i.val < 52 then 18 else if i.val < 53 then 9 else 3
      else
        if i.val < 63 then
          if i.val < 58 then
            if i.val < 55 then 24 else if i.val < 56 then 16 else if i.val < 57 then 7 else 38
          else
            if i.val < 60 then
              if i.val < 59 then 27 else 39
            else
              if i.val < 61 then 2 else if i.val < 62 then 28 else 30
        else
          if i.val < 67 then
            if i.val < 64 then 40 else if i.val < 65 then 41 else if i.val < 66 then 31 else 42
          else
            if i.val < 69 then
              if i.val < 68 then 43 else 44
            else
              if i.val < 70 then 45 else if i.val < 71 then 46 else 44
  else
    if i.val < 108 then
      if i.val < 90 then
        if i.val < 81 then
          if i.val < 76 then
            if i.val < 73 then 29 else if i.val < 74 then 30 else if i.val < 75 then 18 else 16
          else
            if i.val < 78 then
              if i.val < 77 then 47 else 38
            else
              if i.val < 79 then 48 else if i.val < 80 then 49 else 7
        else
          if i.val < 85 then
            if i.val < 82 then 39 else if i.val < 83 then 50 else if i.val < 84 then 40 else 51
          else
            if i.val < 87 then
              if i.val < 86 then 43 else 18
            else
              if i.val < 88 then 52 else if i.val < 89 then 53 else 54
      else
        if i.val < 99 then
          if i.val < 94 then
            if i.val < 91 then 50 else if i.val < 92 then 55 else if i.val < 93 then 54 else 41
          else
            if i.val < 96 then
              if i.val < 95 then 30 else 56
            else
              if i.val < 97 then 47 else if i.val < 98 then 57 else 48
        else
          if i.val < 103 then
            if i.val < 100 then 16 else if i.val < 101 then 49 else if i.val < 102 then 58 else 51
          else
            if i.val < 105 then
              if i.val < 104 then 59 else 53
            else
              if i.val < 106 then 30 else if i.val < 107 then 18 else 45
    else
      if i.val < 126 then
        if i.val < 117 then
          if i.val < 112 then
            if i.val < 109 then 60 else if i.val < 110 then 19 else if i.val < 111 then 61 else 36
          else
            if i.val < 114 then
              if i.val < 113 then 58 else 62
            else
              if i.val < 115 then 56 else if i.val < 116 then 63 else 57
        else
          if i.val < 121 then
            if i.val < 118 then 64 else if i.val < 119 then 59 else if i.val < 120 then 61 else 3
          else
            if i.val < 123 then
              if i.val < 122 then 30 else 18
            else
              if i.val < 124 then 65 else if i.val < 125 then 33 else 34
      else
        if i.val < 135 then
          if i.val < 130 then
            if i.val < 127 then 64 else if i.val < 128 then 66 else if i.val < 129 then 63 else 67
          else
            if i.val < 132 then
              if i.val < 131 then 9 else 3
            else
              if i.val < 133 then 30 else if i.val < 134 then 18 else 10
        else
          if i.val < 139 then
            if i.val < 136 then 67 else if i.val < 137 then 66 else if i.val < 138 then 9 else 3
          else
            if i.val < 141 then
              if i.val < 140 then 30 else 21
            else
              if i.val < 142 then 9 else if i.val < 143 then 3 else 9

def nextLow (i : Fin 68) : Fin 68 :=
  if i.val < 34 then
    if i.val < 17 then
      if i.val < 8 then
        if i.val < 4 then
          if i.val < 1 then 0 else if i.val < 2 then 3 else if i.val < 3 then 0 else 8
        else
          if i.val < 5 then 10 else if i.val < 6 then 3 else if i.val < 7 then 9 else 0
      else
        if i.val < 12 then
          if i.val < 9 then 9 else if i.val < 10 then 8 else if i.val < 11 then 19 else 21
        else
          if i.val < 14 then
            if i.val < 13 then 10 else 3
          else
            if i.val < 15 then 9 else if i.val < 16 then 27 else 0
    else
      if i.val < 25 then
        if i.val < 21 then
          if i.val < 18 then 8 else if i.val < 19 then 8 else if i.val < 20 then 31 else 34
        else
          if i.val < 22 then 19 else if i.val < 23 then 21 else if i.val < 24 then 36 else 8
      else
        if i.val < 29 then
          if i.val < 26 then 3 else if i.val < 27 then 9 else if i.val < 28 then 6 else 27
        else
          if i.val < 31 then
            if i.val < 30 then 40 else 8
          else
            if i.val < 32 then 31 else if i.val < 33 then 44 else 31
  else
    if i.val < 51 then
      if i.val < 42 then
        if i.val < 38 then
          if i.val < 35 then 8 else if i.val < 36 then 34 else if i.val < 37 then 8 else 36
        else
          if i.val < 39 then 6 else if i.val < 40 then 48 else if i.val < 41 then 50 else 40
      else
        if i.val < 46 then
          if i.val < 43 then 18 else if i.val < 44 then 31 else if i.val < 45 then 52 else 50
        else
          if i.val < 48 then
            if i.val < 47 then 44 else 15
          else
            if i.val < 49 then 8 else if i.val < 50 then 48 else 16
    else
      if i.val < 59 then
        if i.val < 55 then
          if i.val < 52 then 16 else if i.val < 53 then 18 else if i.val < 54 then 19 else 52
        else
          if i.val < 56 then 19 else if i.val < 57 then 15 else if i.val < 58 then 8 else 16
      else
        if i.val < 63 then
          if i.val < 60 then 16 else if i.val < 61 then 18 else if i.val < 62 then 19 else 19
        else
          if i.val < 65 then
            if i.val < 64 then 49 else 16
          else
            if i.val < 66 then 18 else if i.val < 67 then 49 else 16

def nextHigh (i : Fin 68) : Fin 68 :=
  if i.val < 34 then
    if i.val < 17 then
      if i.val < 8 then
        if i.val < 4 then
          if i.val < 1 then 1 else if i.val < 2 then 4 else if i.val < 3 then 6 else 8
        else
          if i.val < 5 then 11 else if i.val < 6 then 11 else if i.val < 7 then 12 else 15
      else
        if i.val < 12 then
          if i.val < 9 then 17 else if i.val < 10 then 8 else if i.val < 11 then 20 else 22
        else
          if i.val < 14 then
            if i.val < 13 then 11 else 24
          else
            if i.val < 15 then 22 else if i.val < 16 then 4 else 15
    else
      if i.val < 25 then
        if i.val < 21 then
          if i.val < 18 then 8 else if i.val < 19 then 8 else if i.val < 20 then 32 else 17
        else
          if i.val < 22 then 20 else if i.val < 23 then 22 else if i.val < 24 then 24 else 8
      else
        if i.val < 29 then
          if i.val < 26 then 24 else if i.val < 27 then 17 else if i.val < 28 then 6 else 11
        else
          if i.val < 31 then
            if i.val < 30 then 40 else 8
          else
            if i.val < 32 then 42 else if i.val < 33 then 45 else 32
  else
    if i.val < 51 then
      if i.val < 42 then
        if i.val < 38 then
          if i.val < 35 then 8 else if i.val < 36 then 17 else if i.val < 37 then 8 else 24
        else
          if i.val < 39 then 6 else if i.val < 40 then 24 else if i.val < 41 then 40 else 40
      else
        if i.val < 46 then
          if i.val < 43 then 45 else if i.val < 44 then 42 else if i.val < 45 then 52 else 40
        else
          if i.val < 48 then
            if i.val < 47 then 45 else 15
          else
            if i.val < 49 then 8 else if i.val < 50 then 24 else 49
    else
      if i.val < 59 then
        if i.val < 55 then
          if i.val < 52 then 25 else if i.val < 53 then 45 else if i.val < 54 then 26 else 52
        else
          if i.val < 56 then 26 else if i.val < 57 then 15 else if i.val < 58 then 8 else 25
      else
        if i.val < 63 then
          if i.val < 60 then 8 else if i.val < 61 then 13 else if i.val < 62 then 26 else 26
        else
          if i.val < 65 then
            if i.val < 64 then 49 else 8
          else
            if i.val < 66 then 26 else if i.val < 67 then 49 else 49

def nextTurn (i : Fin 68) : Fin 68 :=
  if i.val < 34 then
    if i.val < 17 then
      if i.val < 8 then
        if i.val < 4 then
          if i.val < 1 then 2 else if i.val < 2 then 5 else if i.val < 3 then 7 else 9
        else
          if i.val < 5 then 12 else if i.val < 6 then 13 else if i.val < 7 then 14 else 16
      else
        if i.val < 12 then
          if i.val < 9 then 6 else if i.val < 10 then 18 else if i.val < 11 then 21 else 22
        else
          if i.val < 14 then
            if i.val < 13 then 23 else 25
          else
            if i.val < 15 then 26 else if i.val < 16 then 28 else 0
    else
      if i.val < 25 then
        if i.val < 21 then
          if i.val < 18 then 29 else if i.val < 19 then 30 else if i.val < 20 then 33 else 35
        else
          if i.val < 22 then 19 else if i.val < 23 then 20 else if i.val < 24 then 37 else 17
      else
        if i.val < 29 then
          if i.val < 26 then 1 else if i.val < 27 then 8 else if i.val < 28 then 38 else 39
        else
          if i.val < 31 then
            if i.val < 30 then 41 else 3
          else
            if i.val < 32 then 43 else if i.val < 33 then 46 else 10
  else
    if i.val < 51 then
      if i.val < 42 then
        if i.val < 38 then
          if i.val < 35 then 44 else if i.val < 36 then 11 else if i.val < 37 then 34 else 4
        else
          if i.val < 39 then 47 else if i.val < 40 then 49 else if i.val < 41 then 51 else 24
      else
        if i.val < 46 then
          if i.val < 43 then 52 else if i.val < 44 then 53 else if i.val < 45 then 54 else 40
        else
          if i.val < 48 then
            if i.val < 47 then 55 else 56
          else
            if i.val < 49 then 57 else if i.val < 50 then 15 else 58
    else
      if i.val < 59 then
        if i.val < 55 then
          if i.val < 52 then 59 else if i.val < 53 then 60 else if i.val < 54 then 61 else 36
        else
          if i.val < 56 then 62 else if i.val < 57 then 27 else if i.val < 58 then 63 else 64
      else
        if i.val < 63 then
          if i.val < 60 then 45 else if i.val < 61 then 65 else if i.val < 62 then 31 else 32
        else
          if i.val < 65 then
            if i.val < 64 then 66 else 67
          else
            if i.val < 66 then 42 else if i.val < 67 then 48 else 50

def rep (i : Fin 68) : Fin 144 :=
  if i.val < 34 then
    if i.val < 17 then
      if i.val < 8 then
        if i.val < 4 then
          if i.val < 1 then 0 else if i.val < 2 then 1 else if i.val < 3 then 2 else 3
        else
          if i.val < 5 then 4 else if i.val < 6 then 5 else if i.val < 7 then 7 else 8
      else
        if i.val < 12 then
          if i.val < 9 then 9 else if i.val < 10 then 10 else if i.val < 11 then 11 else 12
        else
          if i.val < 14 then
            if i.val < 13 then 13 else 15
          else
            if i.val < 15 then 17 else if i.val < 16 then 19 else 20
    else
      if i.val < 25 then
        if i.val < 21 then
          if i.val < 18 then 22 else if i.val < 19 then 23 else if i.val < 20 then 24 else 25
        else
          if i.val < 22 then 26 else if i.val < 23 then 27 else if i.val < 24 then 28 else 31
      else
        if i.val < 29 then
          if i.val < 26 then 32 else if i.val < 27 then 34 else if i.val < 28 then 36 else 37
        else
          if i.val < 31 then
            if i.val < 30 then 41 else 42
          else
            if i.val < 32 then 43 else if i.val < 33 then 44 else 45
  else
    if i.val < 51 then
      if i.val < 42 then
        if i.val < 38 then
          if i.val < 35 then 46 else if i.val < 36 then 48 else if i.val < 37 then 49 else 50
        else
          if i.val < 39 then 57 else if i.val < 40 then 59 else if i.val < 41 then 63 else 64
      else
        if i.val < 46 then
          if i.val < 43 then 66 else if i.val < 44 then 67 else if i.val < 45 then 68 else 69
        else
          if i.val < 48 then
            if i.val < 47 then 70 else 76
          else
            if i.val < 49 then 78 else if i.val < 50 then 79 else 82
    else
      if i.val < 59 then
        if i.val < 55 then
          if i.val < 52 then 84 else if i.val < 53 then 87 else if i.val < 54 then 88 else 89
        else
          if i.val < 56 then 91 else if i.val < 57 then 95 else if i.val < 58 then 97 else 101
      else
        if i.val < 63 then
          if i.val < 60 then 103 else if i.val < 61 then 108 else if i.val < 62 then 110 else 113
        else
          if i.val < 65 then
            if i.val < 64 then 115 else 117
          else
            if i.val < 66 then 123 else if i.val < 67 then 127 else 129

def bits (i : Fin 144) : Seeker.Origin188.Gates := fun j => (mask i).testBit j.val

def nextState (i : Fin 144) (b : Fin 3) : Fin 144 := if b = 0 then low i else if b = 1 then high i else turn i

def advance (i : Fin 68) (b : Fin 3) : Fin 68 := if b = 0 then nextLow i else if b = 1 then nextHigh i else nextTurn i

def firstSign (i : Fin 68) : Bool := bits (rep i) 3

def code (u : List (Fin 3)) : Fin 68 := u.foldl advance (tag 0)

def decode (i : Fin 68) (v : List (Fin 3)) : Bool := firstSign (v.foldl advance i)

end Seeker.Sign189.WideTable
