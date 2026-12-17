/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_TheThreeCommandRingTable
title: A finite table for the first output sign with changes of input and rotations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original low and high operations, rotation of the output signs, and held start.
statement: The table gives a proposed closed set of 180 states and 132 labels for predicting the first sign. The theorem file checks the transitions on the original operations.
-/
import Definitions.Def_APFSeeker_TheTwoSignsAsTheOnlyContactsOfTheServedRing

set_option autoImplicit false

namespace Seeker.Origin188.ThreeCommands

def mask (i : Fin 180) : ℕ :=
  if i.val < 90 then
    if i.val < 45 then
      if i.val < 22 then
        if i.val < 11 then
          if i.val < 5 then
            if i.val < 2 then
              if i.val < 1 then 73 else 72
            else
              if i.val < 3 then 201 else if i.val < 4 then 75 else 74
          else
            if i.val < 8 then
              if i.val < 6 then 200 else if i.val < 7 then 8 else 193
            else
              if i.val < 9 then 9 else if i.val < 10 then 203 else 11
        else
          if i.val < 16 then
            if i.val < 13 then
              if i.val < 12 then 10 else 202
            else
              if i.val < 14 then 192 else if i.val < 15 then 219 else 136
          else
            if i.val < 19 then
              if i.val < 17 then 40 else if i.val < 18 then 65 else 217
            else
              if i.val < 20 then 137 else if i.val < 21 then 195 else 153
      else
        if i.val < 33 then
          if i.val < 27 then
            if i.val < 24 then
              if i.val < 23 then 139 else 155
            else
              if i.val < 25 then 138 else if i.val < 26 then 194 else 46
          else
            if i.val < 30 then
              if i.val < 28 then 64 else if i.val < 29 then 0 else 211
            else
              if i.val < 31 then 154 else if i.val < 32 then 128 else 91
        else
          if i.val < 39 then
            if i.val < 36 then
              if i.val < 34 then 168 else if i.val < 35 then 105 else 104
            else
              if i.val < 37 then 209 else if i.val < 38 then 152 else 129
          else
            if i.val < 42 then
              if i.val < 40 then 67 else if i.val < 41 then 144 else 145
            else
              if i.val < 43 then 131 else if i.val < 44 then 147 else 130
    else
      if i.val < 67 then
        if i.val < 56 then
          if i.val < 50 then
            if i.val < 47 then
              if i.val < 46 then 66 else 17
            else
              if i.val < 48 then 174 else if i.val < 49 then 111 else 110
          else
            if i.val < 53 then
              if i.val < 51 then 255 else if i.val < 52 then 238 else 83
            else
              if i.val < 54 then 146 else if i.val < 55 then 190 else 1
        else
          if i.val < 61 then
            if i.val < 58 then
              if i.val < 57 then 26 else 160
            else
              if i.val < 59 then 233 else if i.val < 60 then 232 else 81
          else
            if i.val < 64 then
              if i.val < 62 then 184 else if i.val < 63 then 41 else 150
            else
              if i.val < 65 then 134 else if i.val < 66 then 16 else 3
      else
        if i.val < 78 then
          if i.val < 72 then
            if i.val < 69 then
              if i.val < 68 then 19 else 2
            else
              if i.val < 70 then 47 else if i.val < 71 then 25 else 166
          else
            if i.val < 75 then
              if i.val < 73 then 239 else if i.val < 74 then 247 else 230
            else
              if i.val < 76 then 18 else if i.val < 77 then 182 else 249
        else
          if i.val < 84 then
            if i.val < 81 then
              if i.val < 79 then 62 else if i.val < 80 then 32 else 225
            else
              if i.val < 82 then 224 else if i.val < 83 then 89 else 176
          else
            if i.val < 87 then
              if i.val < 85 then 169 else if i.val < 86 then 148 else 132
            else
              if i.val < 88 then 22 else if i.val < 89 then 180 else 164
  else
    if i.val < 135 then
      if i.val < 112 then
        if i.val < 101 then
          if i.val < 95 then
            if i.val < 92 then
              if i.val < 91 then 6 else 215
            else
              if i.val < 93 then 198 else if i.val < 94 then 24 else 185
          else
            if i.val < 98 then
              if i.val < 96 then 27 else if i.val < 97 then 191 else 175
            else
              if i.val < 99 then 52 else if i.val < 100 then 36 else 38
        else
          if i.val < 106 then
            if i.val < 103 then
              if i.val < 102 then 231 else 119
            else
              if i.val < 104 then 102 else if i.val < 105 then 151 else 20
          else
            if i.val < 109 then
              if i.val < 107 then 4 else if i.val < 108 then 54 else 241
            else
              if i.val < 110 then 127 else if i.val < 111 then 97 else 96
      else
        if i.val < 123 then
          if i.val < 117 then
            if i.val < 114 then
              if i.val < 113 then 48 else 161
            else
              if i.val < 115 then 149 else if i.val < 116 then 30 else 181
          else
            if i.val < 120 then
              if i.val < 118 then 14 else if i.val < 119 then 87 else 70
            else
              if i.val < 121 then 177 else if i.val < 122 then 183 else 167
        else
          if i.val < 129 then
            if i.val < 126 then
              if i.val < 124 then 85 else if i.val < 125 then 68 else 60
            else
              if i.val < 127 then 117 else if i.val < 128 then 100 else 44
          else
            if i.val < 132 then
              if i.val < 130 then 53 else if i.val < 131 then 103 else 37
            else
              if i.val < 133 then 23 else if i.val < 134 then 213 else 196
    else
      if i.val < 157 then
        if i.val < 146 then
          if i.val < 140 then
            if i.val < 137 then
              if i.val < 136 then 28 else 245
            else
              if i.val < 138 then 228 else if i.val < 139 then 12 else 21
          else
            if i.val < 143 then
              if i.val < 141 then 113 else if i.val < 142 then 56 else 33
            else
              if i.val < 144 then 158 else if i.val < 145 then 142 else 95
        else
          if i.val < 151 then
            if i.val < 148 then
              if i.val < 147 then 78 else 49
            else
              if i.val < 149 then 55 else if i.val < 150 then 39 else 93
          else
            if i.val < 154 then
              if i.val < 152 then 101 else if i.val < 153 then 76 else 188
            else
              if i.val < 155 then 125 else if i.val < 156 then 108 else 172
      else
        if i.val < 168 then
          if i.val < 162 then
            if i.val < 159 then
              if i.val < 158 then 61 else 45
            else
              if i.val < 160 then 31 else if i.val < 161 then 156 else 140
          else
            if i.val < 165 then
              if i.val < 163 then 29 else if i.val < 164 then 121 else 223
            else
              if i.val < 166 then 206 else if i.val < 167 then 57 else 63
        else
          if i.val < 174 then
            if i.val < 171 then
              if i.val < 169 then 221 else if i.val < 170 then 109 else 204
            else
              if i.val < 172 then 253 else if i.val < 173 then 236 else 189
          else
            if i.val < 177 then
              if i.val < 175 then 173 else if i.val < 176 then 159 else 157
            else
              if i.val < 178 then 237 else if i.val < 179 then 165 else 229

def low (i : Fin 180) : Fin 180 :=
  if i.val < 90 then
    if i.val < 45 then
      if i.val < 22 then
        if i.val < 11 then
          if i.val < 5 then
            if i.val < 2 then
              if i.val < 1 then 0 else 3
            else
              if i.val < 3 then 6 else if i.val < 4 then 8 else 10
          else
            if i.val < 8 then
              if i.val < 6 then 11 else if i.val < 7 then 14 else 16
            else
              if i.val < 9 then 18 else if i.val < 10 then 6 else 21
        else
          if i.val < 16 then
            if i.val < 13 then
              if i.val < 12 then 23 else 11
            else
              if i.val < 14 then 26 else if i.val < 15 then 28 else 30
          else
            if i.val < 19 then
              if i.val < 17 then 32 else if i.val < 18 then 34 else 28
            else
              if i.val < 20 then 37 else if i.val < 21 then 16 else 40
      else
        if i.val < 33 then
          if i.val < 27 then
            if i.val < 24 then
              if i.val < 23 then 37 else 40
            else
              if i.val < 25 then 30 else if i.val < 26 then 26 else 46
          else
            if i.val < 30 then
              if i.val < 28 then 48 else if i.val < 29 then 50 else 28
            else
              if i.val < 31 then 53 else if i.val < 32 then 54 else 55
        else
          if i.val < 39 then
            if i.val < 36 then
              if i.val < 34 then 56 else if i.val < 35 then 0 else 3
            else
              if i.val < 37 then 28 else if i.val < 38 then 53 else 61
          else
            if i.val < 42 then
              if i.val < 40 then 62 else if i.val < 41 then 63 else 40
            else
              if i.val < 43 then 61 else if i.val < 44 then 40 else 54
    else
      if i.val < 67 then
        if i.val < 56 then
          if i.val < 50 then
            if i.val < 47 then
              if i.val < 46 then 69 else 36
            else
              if i.val < 48 then 65 else if i.val < 49 then 55 else 55
          else
            if i.val < 53 then
              if i.val < 51 then 28 else if i.val < 52 then 28 else 55
            else
              if i.val < 54 then 63 else if i.val < 55 then 65 else 77
        else
          if i.val < 61 then
            if i.val < 58 then
              if i.val < 57 then 43 else 78
            else
              if i.val < 59 then 6 else if i.val < 60 then 11 else 17
          else
            if i.val < 64 then
              if i.val < 62 then 75 else if i.val < 63 then 82 else 85
            else
              if i.val < 65 then 88 else if i.val < 66 then 91 else 94
      else
        if i.val < 78 then
          if i.val < 72 then
            if i.val < 69 then
              if i.val < 68 then 41 else 96
            else
              if i.val < 70 then 46 else if i.val < 71 then 36 else 98
          else
            if i.val < 75 then
              if i.val < 73 then 28 else if i.val < 74 then 28 else 99
            else
              if i.val < 76 then 104 else if i.val < 77 then 105 else 28
        else
          if i.val < 84 then
            if i.val < 81 then
              if i.val < 79 then 46 else if i.val < 80 then 109 else 16
            else
              if i.val < 82 then 26 else if i.val < 83 then 17 else 87
          else
            if i.val < 87 then
              if i.val < 85 then 93 else if i.val < 86 then 85 else 88
            else
              if i.val < 88 then 114 else if i.val < 89 then 105 else 98
  else
    if i.val < 135 then
      if i.val < 112 then
        if i.val < 101 then
          if i.val < 95 then
            if i.val < 92 then
              if i.val < 91 then 116 else 28
            else
              if i.val < 93 then 99 else if i.val < 94 then 29 else 65
          else
            if i.val < 98 then
              if i.val < 96 then 41 else if i.val < 97 then 65 else 65
            else
              if i.val < 99 then 123 else if i.val < 100 then 126 else 129
        else
          if i.val < 106 then
            if i.val < 103 then
              if i.val < 102 then 79 else 55
            else
              if i.val < 104 then 131 else if i.val < 105 then 40 else 133
          else
            if i.val < 109 then
              if i.val < 107 then 136 else if i.val < 108 then 139 else 28
            else
              if i.val < 110 then 55 else if i.val < 111 then 34 else 48
      else
        if i.val < 123 then
          if i.val < 117 then
            if i.val < 114 then
              if i.val < 113 then 118 else 141
            else
              if i.val < 115 then 40 else if i.val < 116 then 41 else 65
          else
            if i.val < 120 then
              if i.val < 118 then 41 else if i.val < 119 then 55 else 131
            else
              if i.val < 121 then 65 else if i.val < 122 then 65 else 112
        else
          if i.val < 129 then
            if i.val < 126 then
              if i.val < 124 then 17 else if i.val < 125 then 151 else 60
            else
              if i.val < 127 then 17 else if i.val < 128 then 151 else 60
          else
            if i.val < 132 then
              if i.val < 130 then 60 else if i.val < 131 then 142 else 140
            else
              if i.val < 133 then 41 else if i.val < 134 then 28 else 99
    else
      if i.val < 157 then
        if i.val < 146 then
          if i.val < 140 then
            if i.val < 137 then
              if i.val < 136 then 36 else 28
            else
              if i.val < 138 then 99 else if i.val < 139 then 36 else 36
          else
            if i.val < 143 then
              if i.val < 141 then 17 else if i.val < 142 then 52 else 163
            else
              if i.val < 144 then 40 else if i.val < 145 then 40 else 55
        else
          if i.val < 151 then
            if i.val < 148 then
              if i.val < 147 then 55 else 60
            else
              if i.val < 149 then 46 else if i.val < 150 then 147 else 17
          else
            if i.val < 154 then
              if i.val < 152 then 110 else if i.val < 153 then 17 else 65
            else
              if i.val < 155 then 17 else if i.val < 156 then 17 else 65
      else
        if i.val < 168 then
          if i.val < 162 then
            if i.val < 159 then
              if i.val < 158 then 60 else 60
            else
              if i.val < 160 then 41 else if i.val < 161 then 40 else 40
          else
            if i.val < 165 then
              if i.val < 163 then 36 else if i.val < 164 then 17 else 28
            else
              if i.val < 166 then 28 else if i.val < 167 then 60 else 46
        else
          if i.val < 174 then
            if i.val < 171 then
              if i.val < 169 then 28 else if i.val < 170 then 17 else 28
            else
              if i.val < 172 then 28 else if i.val < 173 then 28 else 65
          else
            if i.val < 177 then
              if i.val < 175 then 65 else if i.val < 176 then 40 else 40
            else
              if i.val < 178 then 28 else if i.val < 179 then 112 else 79

def high (i : Fin 180) : Fin 180 :=
  if i.val < 90 then
    if i.val < 45 then
      if i.val < 22 then
        if i.val < 11 then
          if i.val < 5 then
            if i.val < 2 then
              if i.val < 1 then 1 else 4
            else
              if i.val < 3 then 6 else if i.val < 4 then 6 else 11
          else
            if i.val < 8 then
              if i.val < 6 then 11 else if i.val < 7 then 12 else 16
            else
              if i.val < 9 then 5 else if i.val < 10 then 6 else 15
        else
          if i.val < 16 then
            if i.val < 13 then
              if i.val < 12 then 24 else 11
            else
              if i.val < 14 then 26 else if i.val < 15 then 28 else 24
          else
            if i.val < 19 then
              if i.val < 17 then 4 else if i.val < 18 then 35 else 28
            else
              if i.val < 20 then 15 else if i.val < 21 then 16 else 31
      else
        if i.val < 33 then
          if i.val < 27 then
            if i.val < 24 then
              if i.val < 23 then 15 else 31
            else
              if i.val < 25 then 24 else if i.val < 26 then 26 else 28
          else
            if i.val < 30 then
              if i.val < 28 then 49 else if i.val < 29 then 51 else 28
            else
              if i.val < 31 then 44 else if i.val < 32 then 47 else 28
        else
          if i.val < 39 then
            if i.val < 36 then
              if i.val < 34 then 11 else if i.val < 35 then 1 else 4
            else
              if i.val < 37 then 28 else if i.val < 38 then 44 else 33
          else
            if i.val < 42 then
              if i.val < 40 then 16 else if i.val < 41 then 64 else 31
            else
              if i.val < 43 then 33 else if i.val < 44 then 31 else 47
    else
      if i.val < 67 then
        if i.val < 56 then
          if i.val < 50 then
            if i.val < 47 then
              if i.val < 46 then 26 else 13
            else
              if i.val < 48 then 28 else if i.val < 49 then 28 else 28
          else
            if i.val < 53 then
              if i.val < 51 then 28 else if i.val < 52 then 28 else 28
            else
              if i.val < 54 then 64 else if i.val < 55 then 28 else 59
        else
          if i.val < 61 then
            if i.val < 58 then
              if i.val < 57 then 44 else 26
            else
              if i.val < 59 then 6 else if i.val < 60 then 11 else 27
          else
            if i.val < 64 then
              if i.val < 62 then 68 else if i.val < 63 then 1 else 86
            else
              if i.val < 65 then 89 else if i.val < 66 then 92 else 33
      else
        if i.val < 78 then
          if i.val < 72 then
            if i.val < 69 then
              if i.val < 68 then 31 else 47
            else
              if i.val < 70 then 28 else if i.val < 71 then 13 else 99
          else
            if i.val < 75 then
              if i.val < 73 then 28 else if i.val < 74 then 28 else 99
            else
              if i.val < 76 then 64 else if i.val < 77 then 106 else 28
        else
          if i.val < 84 then
            if i.val < 81 then
              if i.val < 79 then 28 else if i.val < 80 then 49 else 16
            else
              if i.val < 82 then 26 else if i.val < 83 then 27 else 90
          else
            if i.val < 87 then
              if i.val < 85 then 6 else if i.val < 86 then 86 else 89
            else
              if i.val < 88 then 86 else if i.val < 89 then 106 else 99
  else
    if i.val < 135 then
      if i.val < 112 then
        if i.val < 101 then
          if i.val < 95 then
            if i.val < 92 then
              if i.val < 91 then 89 else 28
            else
              if i.val < 93 then 99 else if i.val < 94 then 25 else 28
          else
            if i.val < 98 then
              if i.val < 96 then 31 else if i.val < 97 then 28 else 28
            else
              if i.val < 99 then 124 else if i.val < 100 then 127 else 99
        else
          if i.val < 106 then
            if i.val < 103 then
              if i.val < 102 then 79 else 28
            else
              if i.val < 104 then 99 else if i.val < 105 then 31 else 134
          else
            if i.val < 109 then
              if i.val < 107 then 137 else if i.val < 108 then 106 else 28
            else
              if i.val < 110 then 28 else if i.val < 111 then 35 else 49
      else
        if i.val < 123 then
          if i.val < 117 then
            if i.val < 114 then
              if i.val < 113 then 119 else 16
            else
              if i.val < 115 then 31 else if i.val < 116 then 31 else 28
          else
            if i.val < 120 then
              if i.val < 118 then 31 else if i.val < 119 then 28 else 99
            else
              if i.val < 121 then 28 else if i.val < 122 then 28 else 79
        else
          if i.val < 129 then
            if i.val < 126 then
              if i.val < 124 then 27 else if i.val < 125 then 127 else 27
            else
              if i.val < 127 then 27 else if i.val < 128 then 127 else 27
          else
            if i.val < 132 then
              if i.val < 130 then 27 else if i.val < 131 then 79 else 111
            else
              if i.val < 133 then 31 else if i.val < 134 then 28 else 99
    else
      if i.val < 157 then
        if i.val < 146 then
          if i.val < 140 then
            if i.val < 137 then
              if i.val < 136 then 13 else 28
            else
              if i.val < 138 then 99 else if i.val < 139 then 13 else 13
          else
            if i.val < 143 then
              if i.val < 141 then 27 else if i.val < 142 then 45 else 35
            else
              if i.val < 144 then 31 else if i.val < 145 then 31 else 28
        else
          if i.val < 151 then
            if i.val < 148 then
              if i.val < 147 then 28 else 27
            else
              if i.val < 149 then 28 else if i.val < 150 then 79 else 27
          else
            if i.val < 154 then
              if i.val < 152 then 111 else if i.val < 153 then 27 else 28
            else
              if i.val < 155 then 27 else if i.val < 156 then 27 else 28
      else
        if i.val < 168 then
          if i.val < 162 then
            if i.val < 159 then
              if i.val < 158 then 27 else 27
            else
              if i.val < 160 then 31 else if i.val < 161 then 31 else 31
          else
            if i.val < 165 then
              if i.val < 163 then 13 else if i.val < 164 then 27 else 28
            else
              if i.val < 166 then 28 else if i.val < 167 then 27 else 28
        else
          if i.val < 174 then
            if i.val < 171 then
              if i.val < 169 then 28 else if i.val < 170 then 27 else 28
            else
              if i.val < 172 then 28 else if i.val < 173 then 28 else 28
          else
            if i.val < 177 then
              if i.val < 175 then 28 else if i.val < 176 then 31 else 31
            else
              if i.val < 178 then 28 else if i.val < 179 then 79 else 79

def turn (i : Fin 180) : Fin 180 :=
  if i.val < 90 then
    if i.val < 45 then
      if i.val < 22 then
        if i.val < 11 then
          if i.val < 5 then
            if i.val < 2 then
              if i.val < 1 then 2 else 5
            else
              if i.val < 3 then 7 else if i.val < 4 then 9 else 12
          else
            if i.val < 8 then
              if i.val < 6 then 13 else if i.val < 7 then 15 else 17
            else
              if i.val < 9 then 19 else if i.val < 10 then 20 else 22
        else
          if i.val < 16 then
            if i.val < 13 then
              if i.val < 12 then 24 else 25
            else
              if i.val < 14 then 27 else if i.val < 15 then 29 else 31
          else
            if i.val < 19 then
              if i.val < 17 then 33 else if i.val < 18 then 0 else 36
            else
              if i.val < 20 then 38 else if i.val < 21 then 39 else 41
      else
        if i.val < 33 then
          if i.val < 27 then
            if i.val < 24 then
              if i.val < 23 then 42 else 43
            else
              if i.val < 25 then 44 else if i.val < 26 then 45 else 47
          else
            if i.val < 30 then
              if i.val < 28 then 1 else if i.val < 29 then 6 else 52
            else
              if i.val < 31 then 53 else if i.val < 32 then 28 else 14
        else
          if i.val < 39 then
            if i.val < 36 then
              if i.val < 34 then 57 else if i.val < 35 then 58 else 59
            else
              if i.val < 37 then 60 else if i.val < 38 then 40 else 55
          else
            if i.val < 42 then
              if i.val < 40 then 3 else if i.val < 41 then 65 else 46
            else
              if i.val < 43 then 66 else if i.val < 44 then 67 else 68
    else
      if i.val < 67 then
        if i.val < 56 then
          if i.val < 50 then
            if i.val < 47 then
              if i.val < 46 then 4 else 70
            else
              if i.val < 48 then 71 else if i.val < 49 then 72 else 51
          else
            if i.val < 53 then
              if i.val < 51 then 73 else if i.val < 52 then 74 else 32
            else
              if i.val < 54 then 75 else if i.val < 55 then 76 else 8
        else
          if i.val < 61 then
            if i.val < 58 then
              if i.val < 57 then 30 else 79
            else
              if i.val < 59 then 80 else if i.val < 60 then 81 else 82
          else
            if i.val < 64 then
              if i.val < 62 then 83 else if i.val < 63 then 84 else 87
            else
              if i.val < 65 then 90 else if i.val < 66 then 93 else 10
      else
        if i.val < 78 then
          if i.val < 72 then
            if i.val < 69 then
              if i.val < 68 then 95 else 11
            else
              if i.val < 70 then 97 else if i.val < 71 then 21 else 100
          else
            if i.val < 75 then
              if i.val < 73 then 101 else if i.val < 74 then 102 else 103
            else
              if i.val < 76 then 56 else if i.val < 77 then 107 else 108
        else
          if i.val < 84 then
            if i.val < 81 then
              if i.val < 79 then 54 else if i.val < 80 then 16 else 110
            else
              if i.val < 82 then 111 else if i.val < 83 then 18 else 112
          else
            if i.val < 87 then
              if i.val < 85 then 113 else if i.val < 86 then 105 else 106
            else
              if i.val < 88 then 115 else if i.val < 89 then 98 else 99
  else
    if i.val < 135 then
      if i.val < 112 then
        if i.val < 101 then
          if i.val < 95 then
            if i.val < 92 then
              if i.val < 91 then 117 else 118
            else
              if i.val < 93 then 119 else if i.val < 94 then 37 else 120
          else
            if i.val < 98 then
              if i.val < 96 then 23 else if i.val < 97 then 121 else 122
            else
              if i.val < 99 then 125 else if i.val < 100 then 128 else 26
        else
          if i.val < 106 then
            if i.val < 103 then
              if i.val < 102 then 130 else 109
            else
              if i.val < 104 then 49 else if i.val < 105 then 132 else 135
          else
            if i.val < 109 then
              if i.val < 107 then 138 else if i.val < 108 then 78 else 140
            else
              if i.val < 110 then 50 else if i.val < 111 then 34 else 35
      else
        if i.val < 123 then
          if i.val < 117 then
            if i.val < 114 then
              if i.val < 113 then 141 else 142
            else
              if i.val < 115 then 139 else if i.val < 116 then 143 else 129
          else
            if i.val < 120 then
              if i.val < 118 then 144 else if i.val < 119 then 145 else 146
            else
              if i.val < 121 then 147 else if i.val < 122 then 148 else 149
        else
          if i.val < 129 then
            if i.val < 126 then
              if i.val < 124 then 150 else if i.val < 125 then 152 else 153
            else
              if i.val < 127 then 154 else if i.val < 128 then 155 else 156
          else
            if i.val < 132 then
              if i.val < 130 then 157 else if i.val < 131 then 48 else 158
            else
              if i.val < 133 then 159 else if i.val < 134 then 123 else 124
    else
      if i.val < 157 then
        if i.val < 146 then
          if i.val < 140 then
            if i.val < 137 then
              if i.val < 136 then 160 else 126
            else
              if i.val < 138 then 127 else if i.val < 139 then 161 else 162
          else
            if i.val < 143 then
              if i.val < 141 then 163 else if i.val < 142 then 61 else 62
            else
              if i.val < 144 then 63 else if i.val < 145 then 64 else 164
        else
          if i.val < 151 then
            if i.val < 148 then
              if i.val < 147 then 165 else 166
            else
              if i.val < 149 then 167 else if i.val < 150 then 69 else 168
          else
            if i.val < 154 then
              if i.val < 152 then 169 else if i.val < 153 then 170 else 88
            else
              if i.val < 155 then 171 else if i.val < 156 then 172 else 89
      else
        if i.val < 168 then
          if i.val < 162 then
            if i.val < 159 then
              if i.val < 158 then 173 else 174
            else
              if i.val < 160 then 175 else if i.val < 161 then 85 else 86
          else
            if i.val < 165 then
              if i.val < 163 then 176 else if i.val < 164 then 77 else 91
            else
              if i.val < 166 then 92 else if i.val < 167 then 94 else 96
        else
          if i.val < 174 then
            if i.val < 171 then
              if i.val < 169 then 133 else if i.val < 170 then 177 else 134
            else
              if i.val < 172 then 136 else if i.val < 173 then 137 else 116
          else
            if i.val < 177 then
              if i.val < 175 then 178 else if i.val < 176 then 104 else 114
            else
              if i.val < 178 then 179 else if i.val < 179 then 131 else 151

def tag (i : Fin 180) : Fin 132 :=
  if i.val < 90 then
    if i.val < 45 then
      if i.val < 22 then
        if i.val < 11 then
          if i.val < 5 then
            if i.val < 2 then
              if i.val < 1 then 0 else 1
            else
              if i.val < 3 then 2 else if i.val < 4 then 3 else 4
          else
            if i.val < 8 then
              if i.val < 6 then 5 else if i.val < 7 then 6 else 7
            else
              if i.val < 9 then 8 else if i.val < 10 then 9 else 10
        else
          if i.val < 16 then
            if i.val < 13 then
              if i.val < 12 then 11 else 12
            else
              if i.val < 14 then 13 else if i.val < 15 then 14 else 15
          else
            if i.val < 19 then
              if i.val < 17 then 16 else if i.val < 18 then 17 else 18
            else
              if i.val < 20 then 19 else if i.val < 21 then 20 else 21
      else
        if i.val < 33 then
          if i.val < 27 then
            if i.val < 24 then
              if i.val < 23 then 22 else 23
            else
              if i.val < 25 then 24 else if i.val < 26 then 25 else 26
          else
            if i.val < 30 then
              if i.val < 28 then 27 else if i.val < 29 then 28 else 29
            else
              if i.val < 31 then 30 else if i.val < 32 then 31 else 32
        else
          if i.val < 39 then
            if i.val < 36 then
              if i.val < 34 then 33 else if i.val < 35 then 0 else 1
            else
              if i.val < 37 then 34 else if i.val < 38 then 35 else 36
          else
            if i.val < 42 then
              if i.val < 40 then 37 else if i.val < 41 then 38 else 39
            else
              if i.val < 43 then 40 else if i.val < 44 then 41 else 42
    else
      if i.val < 67 then
        if i.val < 56 then
          if i.val < 50 then
            if i.val < 47 then
              if i.val < 46 then 43 else 44
            else
              if i.val < 48 then 45 else if i.val < 49 then 46 else 47
          else
            if i.val < 53 then
              if i.val < 51 then 14 else if i.val < 52 then 48 else 49
            else
              if i.val < 54 then 50 else if i.val < 55 then 51 else 52
        else
          if i.val < 61 then
            if i.val < 58 then
              if i.val < 57 then 53 else 54
            else
              if i.val < 59 then 2 else if i.val < 60 then 5 else 55
          else
            if i.val < 64 then
              if i.val < 62 then 56 else if i.val < 63 then 57 else 58
            else
              if i.val < 65 then 59 else if i.val < 66 then 60 else 61
      else
        if i.val < 78 then
          if i.val < 72 then
            if i.val < 69 then
              if i.val < 68 then 62 else 63
            else
              if i.val < 70 then 64 else if i.val < 71 then 65 else 66
          else
            if i.val < 75 then
              if i.val < 73 then 67 else if i.val < 74 then 29 else 68
            else
              if i.val < 76 then 69 else if i.val < 77 then 70 else 18
        else
          if i.val < 84 then
            if i.val < 81 then
              if i.val < 79 then 71 else if i.val < 80 then 72 else 7
            else
              if i.val < 82 then 13 else if i.val < 83 then 73 else 74
          else
            if i.val < 87 then
              if i.val < 85 then 75 else if i.val < 86 then 76 else 77
            else
              if i.val < 88 then 78 else if i.val < 89 then 79 else 80
  else
    if i.val < 135 then
      if i.val < 112 then
        if i.val < 101 then
          if i.val < 95 then
            if i.val < 92 then
              if i.val < 91 then 81 else 29
            else
              if i.val < 93 then 68 else if i.val < 94 then 82 else 83
          else
            if i.val < 98 then
              if i.val < 96 then 84 else if i.val < 97 then 85 else 86
            else
              if i.val < 99 then 87 else if i.val < 100 then 88 else 89
        else
          if i.val < 106 then
            if i.val < 103 then
              if i.val < 102 then 90 else 49
            else
              if i.val < 104 then 91 else if i.val < 105 then 41 else 92
          else
            if i.val < 109 then
              if i.val < 107 then 93 else if i.val < 108 then 94 else 34
            else
              if i.val < 110 then 32 else if i.val < 111 then 17 else 27
      else
        if i.val < 123 then
          if i.val < 117 then
            if i.val < 114 then
              if i.val < 113 then 95 else 96
            else
              if i.val < 115 then 39 else if i.val < 116 then 97 else 98
          else
            if i.val < 120 then
              if i.val < 118 then 99 else if i.val < 119 then 49 else 91
            else
              if i.val < 121 then 98 else if i.val < 122 then 100 else 101
        else
          if i.val < 129 then
            if i.val < 126 then
              if i.val < 124 then 55 else if i.val < 125 then 102 else 103
            else
              if i.val < 127 then 55 else if i.val < 128 then 102 else 104
          else
            if i.val < 132 then
              if i.val < 130 then 105 else if i.val < 131 then 106 else 107
            else
              if i.val < 133 then 62 else if i.val < 134 then 34 else 108
    else
      if i.val < 157 then
        if i.val < 146 then
          if i.val < 140 then
            if i.val < 137 then
              if i.val < 136 then 109 else 34
            else
              if i.val < 138 then 108 else if i.val < 139 then 110 else 44
          else
            if i.val < 143 then
              if i.val < 141 then 55 else if i.val < 142 then 111 else 112
            else
              if i.val < 144 then 113 else if i.val < 145 then 114 else 32
        else
          if i.val < 151 then
            if i.val < 148 then
              if i.val < 147 then 47 else 105
            else
              if i.val < 149 then 115 else if i.val < 150 then 116 else 73
          else
            if i.val < 154 then
              if i.val < 152 then 117 else if i.val < 153 then 118 else 119
            else
              if i.val < 155 then 73 else if i.val < 156 then 118 else 120
      else
        if i.val < 168 then
          if i.val < 162 then
            if i.val < 159 then
              if i.val < 158 then 121 else 122
            else
              if i.val < 160 then 84 else if i.val < 161 then 123 else 124
          else
            if i.val < 165 then
              if i.val < 163 then 65 else if i.val < 164 then 73 else 14
            else
              if i.val < 166 then 48 else if i.val < 167 then 121 else 125
        else
          if i.val < 174 then
            if i.val < 171 then
              if i.val < 169 then 18 else if i.val < 170 then 126 else 127
            else
              if i.val < 172 then 18 else if i.val < 173 then 127 else 83
          else
            if i.val < 177 then
              if i.val < 175 then 128 else if i.val < 176 then 23 else 21
            else
              if i.val < 178 then 129 else if i.val < 179 then 130 else 131

def nextLow (i : Fin 132) : Fin 132 :=
  if i.val < 66 then
    if i.val < 33 then
      if i.val < 16 then
        if i.val < 8 then
          if i.val < 4 then
            if i.val < 1 then 0 else if i.val < 2 then 3 else if i.val < 3 then 6 else 8
          else
            if i.val < 5 then 10 else if i.val < 6 then 11 else if i.val < 7 then 14 else 16
        else
          if i.val < 12 then
            if i.val < 9 then 18 else if i.val < 10 then 6 else if i.val < 11 then 21 else 23
          else
            if i.val < 13 then 11 else if i.val < 14 then 26 else if i.val < 15 then 28 else 30
      else
        if i.val < 24 then
          if i.val < 20 then
            if i.val < 17 then 32 else if i.val < 18 then 0 else if i.val < 19 then 28 else 35
          else
            if i.val < 21 then 16 else if i.val < 22 then 38 else if i.val < 23 then 35 else 38
        else
          if i.val < 28 then
            if i.val < 25 then 30 else if i.val < 26 then 26 else if i.val < 27 then 44 else 46
          else
            if i.val < 30 then
              if i.val < 29 then 14 else 28
            else
              if i.val < 31 then 50 else if i.val < 32 then 51 else 52
    else
      if i.val < 49 then
        if i.val < 41 then
          if i.val < 37 then
            if i.val < 34 then 53 else if i.val < 35 then 28 else if i.val < 36 then 50 else 56
          else
            if i.val < 38 then 57 else if i.val < 39 then 58 else if i.val < 40 then 38 else 56
        else
          if i.val < 45 then
            if i.val < 42 then 38 else if i.val < 43 then 51 else if i.val < 44 then 64 else 34
          else
            if i.val < 46 then 60 else if i.val < 47 then 52 else if i.val < 48 then 52 else 28
      else
        if i.val < 57 then
          if i.val < 53 then
            if i.val < 50 then 52 else if i.val < 51 then 58 else if i.val < 52 then 60 else 18
          else
            if i.val < 54 then 41 else if i.val < 55 then 71 else if i.val < 56 then 17 else 69
        else
          if i.val < 61 then
            if i.val < 58 then 73 else if i.val < 59 then 76 else if i.val < 60 then 79 else 29
          else
            if i.val < 63 then
              if i.val < 62 then 83 else 39
            else
              if i.val < 64 then 85 else if i.val < 65 then 44 else 34
  else
    if i.val < 99 then
      if i.val < 82 then
        if i.val < 74 then
          if i.val < 70 then
            if i.val < 67 then 87 else if i.val < 68 then 28 else if i.val < 69 then 88 else 41
          else
            if i.val < 71 then 92 else if i.val < 72 then 44 else if i.val < 73 then 32 else 17
        else
          if i.val < 78 then
            if i.val < 75 then 78 else if i.val < 76 then 82 else if i.val < 77 then 76 else 79
          else
            if i.val < 79 then 39 else if i.val < 80 then 92 else if i.val < 81 then 87 else 98
      else
        if i.val < 90 then
          if i.val < 86 then
            if i.val < 83 then 29 else if i.val < 84 then 60 else if i.val < 85 then 39 else 60
          else
            if i.val < 87 then 60 else if i.val < 88 then 55 else if i.val < 89 then 55 else 105
        else
          if i.val < 94 then
            if i.val < 91 then 72 else if i.val < 92 then 107 else if i.val < 93 then 34 else 34
          else
            if i.val < 96 then
              if i.val < 95 then 44 else 49
            else
              if i.val < 97 then 111 else if i.val < 98 then 39 else 60
    else
      if i.val < 115 then
        if i.val < 107 then
          if i.val < 103 then
            if i.val < 100 then 39 else if i.val < 101 then 60 else if i.val < 102 then 95 else 117
          else
            if i.val < 104 then 55 else if i.val < 105 then 55 else if i.val < 106 then 55 else 112
        else
          if i.val < 111 then
            if i.val < 108 then 55 else if i.val < 109 then 88 else if i.val < 110 then 34 else 34
          else
            if i.val < 112 then 49 else if i.val < 113 then 73 else if i.val < 114 then 38 else 38
      else
        if i.val < 123 then
          if i.val < 119 then
            if i.val < 116 then 44 else if i.val < 117 then 105 else if i.val < 118 then 17 else 17
          else
            if i.val < 120 then 60 else if i.val < 121 then 60 else if i.val < 122 then 55 else 55
        else
          if i.val < 127 then
            if i.val < 124 then 38 else if i.val < 125 then 38 else if i.val < 126 then 44 else 17
          else
            if i.val < 129 then
              if i.val < 128 then 28 else 60
            else
              if i.val < 130 then 28 else if i.val < 131 then 95 else 72

def nextHigh (i : Fin 132) : Fin 132 :=
  if i.val < 66 then
    if i.val < 33 then
      if i.val < 16 then
        if i.val < 8 then
          if i.val < 4 then
            if i.val < 1 then 1 else if i.val < 2 then 4 else if i.val < 3 then 6 else 6
          else
            if i.val < 5 then 11 else if i.val < 6 then 11 else if i.val < 7 then 12 else 16
        else
          if i.val < 12 then
            if i.val < 9 then 5 else if i.val < 10 then 6 else if i.val < 11 then 15 else 24
          else
            if i.val < 13 then 11 else if i.val < 14 then 26 else if i.val < 15 then 28 else 24
      else
        if i.val < 24 then
          if i.val < 20 then
            if i.val < 17 then 4 else if i.val < 18 then 1 else if i.val < 19 then 28 else 15
          else
            if i.val < 21 then 16 else if i.val < 22 then 31 else if i.val < 23 then 15 else 31
        else
          if i.val < 28 then
            if i.val < 25 then 24 else if i.val < 26 then 26 else if i.val < 27 then 28 else 47
          else
            if i.val < 30 then
              if i.val < 29 then 48 else 28
            else
              if i.val < 31 then 42 else if i.val < 32 then 45 else 28
    else
      if i.val < 49 then
        if i.val < 41 then
          if i.val < 37 then
            if i.val < 34 then 11 else if i.val < 35 then 28 else if i.val < 36 then 42 else 33
          else
            if i.val < 38 then 16 else if i.val < 39 then 59 else if i.val < 40 then 31 else 33
        else
          if i.val < 45 then
            if i.val < 42 then 31 else if i.val < 43 then 45 else if i.val < 44 then 26 else 13
          else
            if i.val < 46 then 28 else if i.val < 47 then 28 else if i.val < 48 then 28 else 28
      else
        if i.val < 57 then
          if i.val < 53 then
            if i.val < 50 then 28 else if i.val < 51 then 59 else if i.val < 52 then 28 else 5
          else
            if i.val < 54 then 42 else if i.val < 55 then 26 else if i.val < 56 then 27 else 63
        else
          if i.val < 61 then
            if i.val < 58 then 1 else if i.val < 59 then 77 else if i.val < 60 then 80 else 68
          else
            if i.val < 63 then
              if i.val < 62 then 33 else 31
            else
              if i.val < 64 then 45 else if i.val < 65 then 28 else 13
  else
    if i.val < 99 then
      if i.val < 82 then
        if i.val < 74 then
          if i.val < 70 then
            if i.val < 67 then 88 else if i.val < 68 then 28 else if i.val < 69 then 88 else 59
          else
            if i.val < 71 then 93 else if i.val < 72 then 28 else if i.val < 73 then 47 else 27
        else
          if i.val < 78 then
            if i.val < 75 then 81 else if i.val < 76 then 6 else if i.val < 77 then 77 else 80
          else
            if i.val < 79 then 77 else if i.val < 80 then 93 else if i.val < 81 then 88 else 80
      else
        if i.val < 90 then
          if i.val < 86 then
            if i.val < 83 then 25 else if i.val < 84 then 28 else if i.val < 85 then 31 else 28
          else
            if i.val < 87 then 28 else if i.val < 88 then 102 else if i.val < 89 then 102 else 88
        else
          if i.val < 94 then
            if i.val < 91 then 72 else if i.val < 92 then 88 else if i.val < 93 then 108 else 108
          else
            if i.val < 96 then
              if i.val < 95 then 93 else 91
            else
              if i.val < 97 then 16 else if i.val < 98 then 31 else 28
    else
      if i.val < 115 then
        if i.val < 107 then
          if i.val < 103 then
            if i.val < 100 then 31 else if i.val < 101 then 28 else if i.val < 102 then 72 else 102
          else
            if i.val < 104 then 27 else if i.val < 105 then 27 else if i.val < 106 then 27 else 72
        else
          if i.val < 111 then
            if i.val < 108 then 27 else if i.val < 109 then 88 else if i.val < 110 then 13 else 13
          else
            if i.val < 112 then 43 else if i.val < 113 then 1 else if i.val < 114 then 31 else 31
      else
        if i.val < 123 then
          if i.val < 119 then
            if i.val < 116 then 28 else if i.val < 117 then 72 else if i.val < 118 then 27 else 27
          else
            if i.val < 120 then 28 else if i.val < 121 then 28 else if i.val < 122 then 27 else 27
        else
          if i.val < 127 then
            if i.val < 124 then 31 else if i.val < 125 then 31 else if i.val < 126 then 28 else 27
          else
            if i.val < 129 then
              if i.val < 128 then 28 else 28
            else
              if i.val < 130 then 28 else if i.val < 131 then 72 else 72

def nextTurn (i : Fin 132) : Fin 132 :=
  if i.val < 66 then
    if i.val < 33 then
      if i.val < 16 then
        if i.val < 8 then
          if i.val < 4 then
            if i.val < 1 then 2 else if i.val < 2 then 5 else if i.val < 3 then 7 else 9
          else
            if i.val < 5 then 12 else if i.val < 6 then 13 else if i.val < 7 then 15 else 17
        else
          if i.val < 12 then
            if i.val < 9 then 19 else if i.val < 10 then 20 else if i.val < 11 then 22 else 24
          else
            if i.val < 13 then 25 else if i.val < 14 then 27 else if i.val < 15 then 29 else 31
      else
        if i.val < 24 then
          if i.val < 20 then
            if i.val < 17 then 33 else if i.val < 18 then 0 else if i.val < 19 then 34 else 36
          else
            if i.val < 21 then 37 else if i.val < 22 then 39 else if i.val < 23 then 40 else 41
        else
          if i.val < 28 then
            if i.val < 25 then 42 else if i.val < 26 then 43 else if i.val < 27 then 45 else 1
          else
            if i.val < 30 then
              if i.val < 29 then 6 else 49
            else
              if i.val < 31 then 50 else if i.val < 32 then 28 else 14
    else
      if i.val < 49 then
        if i.val < 41 then
          if i.val < 37 then
            if i.val < 34 then 54 else if i.val < 35 then 55 else if i.val < 36 then 38 else 52
          else
            if i.val < 38 then 3 else if i.val < 39 then 60 else if i.val < 40 then 44 else 61
        else
          if i.val < 45 then
            if i.val < 42 then 62 else if i.val < 43 then 63 else if i.val < 44 then 4 else 65
          else
            if i.val < 46 then 66 else if i.val < 47 then 67 else if i.val < 48 then 48 else 68
      else
        if i.val < 57 then
          if i.val < 53 then
            if i.val < 50 then 32 else if i.val < 51 then 69 else if i.val < 52 then 70 else 8
          else
            if i.val < 54 then 30 else if i.val < 55 then 72 else if i.val < 56 then 73 else 74
        else
          if i.val < 61 then
            if i.val < 58 then 75 else if i.val < 59 then 78 else if i.val < 60 then 81 else 82
          else
            if i.val < 63 then
              if i.val < 62 then 10 else 84
            else
              if i.val < 64 then 11 else if i.val < 65 then 86 else 21
  else
    if i.val < 99 then
      if i.val < 82 then
        if i.val < 74 then
          if i.val < 70 then
            if i.val < 67 then 89 else if i.val < 68 then 90 else if i.val < 69 then 91 else 53
          else
            if i.val < 71 then 94 else if i.val < 72 then 51 else if i.val < 73 then 16 else 18
        else
          if i.val < 78 then
            if i.val < 75 then 95 else if i.val < 76 then 96 else if i.val < 77 then 92 else 93
          else
            if i.val < 79 then 97 else if i.val < 80 then 87 else if i.val < 81 then 88 else 99
      else
        if i.val < 90 then
          if i.val < 86 then
            if i.val < 83 then 35 else if i.val < 84 then 98 else if i.val < 85 then 23 else 100
          else
            if i.val < 87 then 101 else if i.val < 88 then 103 else if i.val < 89 then 104 else 26
        else
          if i.val < 94 then
            if i.val < 91 then 106 else if i.val < 92 then 47 else if i.val < 93 then 109 else 110
          else
            if i.val < 96 then
              if i.val < 95 then 71 else 111
            else
              if i.val < 97 then 112 else if i.val < 98 then 113 else 105
    else
      if i.val < 115 then
        if i.val < 107 then
          if i.val < 103 then
            if i.val < 100 then 114 else if i.val < 101 then 115 else if i.val < 102 then 116 else 118
          else
            if i.val < 104 then 119 else if i.val < 105 then 120 else if i.val < 106 then 121 else 46
        else
          if i.val < 111 then
            if i.val < 108 then 122 else if i.val < 109 then 102 else if i.val < 110 then 123 else 124
          else
            if i.val < 112 then 56 else if i.val < 113 then 57 else if i.val < 114 then 58 else 59
      else
        if i.val < 123 then
          if i.val < 119 then
            if i.val < 116 then 125 else if i.val < 117 then 64 else if i.val < 118 then 126 else 127
          else
            if i.val < 120 then 79 else if i.val < 121 then 80 else if i.val < 122 then 83 else 128
        else
          if i.val < 127 then
            if i.val < 124 then 76 else if i.val < 125 then 77 else if i.val < 126 then 85 else 129
          else
            if i.val < 129 then
              if i.val < 128 then 108 else 130
            else
              if i.val < 130 then 131 else if i.val < 131 then 107 else 117

def rep (i : Fin 132) : Fin 180 :=
  if i.val < 66 then
    if i.val < 33 then
      if i.val < 16 then
        if i.val < 8 then
          if i.val < 4 then
            if i.val < 1 then 0 else if i.val < 2 then 1 else if i.val < 3 then 2 else 3
          else
            if i.val < 5 then 4 else if i.val < 6 then 5 else if i.val < 7 then 6 else 7
        else
          if i.val < 12 then
            if i.val < 9 then 8 else if i.val < 10 then 9 else if i.val < 11 then 10 else 11
          else
            if i.val < 13 then 12 else if i.val < 14 then 13 else if i.val < 15 then 14 else 15
      else
        if i.val < 24 then
          if i.val < 20 then
            if i.val < 17 then 16 else if i.val < 18 then 17 else if i.val < 19 then 18 else 19
          else
            if i.val < 21 then 20 else if i.val < 22 then 21 else if i.val < 23 then 22 else 23
        else
          if i.val < 28 then
            if i.val < 25 then 24 else if i.val < 26 then 25 else if i.val < 27 then 26 else 27
          else
            if i.val < 30 then
              if i.val < 29 then 28 else 29
            else
              if i.val < 31 then 30 else if i.val < 32 then 31 else 32
    else
      if i.val < 49 then
        if i.val < 41 then
          if i.val < 37 then
            if i.val < 34 then 33 else if i.val < 35 then 36 else if i.val < 36 then 37 else 38
          else
            if i.val < 38 then 39 else if i.val < 39 then 40 else if i.val < 40 then 41 else 42
        else
          if i.val < 45 then
            if i.val < 42 then 43 else if i.val < 43 then 44 else if i.val < 44 then 45 else 46
          else
            if i.val < 46 then 47 else if i.val < 47 then 48 else if i.val < 48 then 49 else 51
      else
        if i.val < 57 then
          if i.val < 53 then
            if i.val < 50 then 52 else if i.val < 51 then 53 else if i.val < 52 then 54 else 55
          else
            if i.val < 54 then 56 else if i.val < 55 then 57 else if i.val < 56 then 60 else 61
        else
          if i.val < 61 then
            if i.val < 58 then 62 else if i.val < 59 then 63 else if i.val < 60 then 64 else 65
          else
            if i.val < 63 then
              if i.val < 62 then 66 else 67
            else
              if i.val < 64 then 68 else if i.val < 65 then 69 else 70
  else
    if i.val < 99 then
      if i.val < 82 then
        if i.val < 74 then
          if i.val < 70 then
            if i.val < 67 then 71 else if i.val < 68 then 72 else if i.val < 69 then 74 else 75
          else
            if i.val < 71 then 76 else if i.val < 72 then 78 else if i.val < 73 then 79 else 82
        else
          if i.val < 78 then
            if i.val < 75 then 83 else if i.val < 76 then 84 else if i.val < 77 then 85 else 86
          else
            if i.val < 79 then 87 else if i.val < 80 then 88 else if i.val < 81 then 89 else 90
      else
        if i.val < 90 then
          if i.val < 86 then
            if i.val < 83 then 93 else if i.val < 84 then 94 else if i.val < 85 then 95 else 96
          else
            if i.val < 87 then 97 else if i.val < 88 then 98 else if i.val < 89 then 99 else 100
        else
          if i.val < 94 then
            if i.val < 91 then 101 else if i.val < 92 then 103 else if i.val < 93 then 105 else 106
          else
            if i.val < 96 then
              if i.val < 95 then 107 else 112
            else
              if i.val < 97 then 113 else if i.val < 98 then 115 else 116
    else
      if i.val < 115 then
        if i.val < 107 then
          if i.val < 103 then
            if i.val < 100 then 117 else if i.val < 101 then 121 else if i.val < 102 then 122 else 124
          else
            if i.val < 104 then 125 else if i.val < 105 then 128 else if i.val < 106 then 129 else 130
        else
          if i.val < 111 then
            if i.val < 108 then 131 else if i.val < 109 then 134 else if i.val < 110 then 135 else 138
          else
            if i.val < 112 then 141 else if i.val < 113 then 142 else if i.val < 114 then 143 else 144
      else
        if i.val < 123 then
          if i.val < 119 then
            if i.val < 116 then 148 else if i.val < 117 then 149 else if i.val < 118 then 151 else 152
          else
            if i.val < 120 then 153 else if i.val < 121 then 156 else if i.val < 122 then 157 else 158
        else
          if i.val < 127 then
            if i.val < 124 then 160 else if i.val < 125 then 161 else if i.val < 126 then 167 else 169
          else
            if i.val < 129 then
              if i.val < 128 then 170 else 174
            else
              if i.val < 130 then 177 else if i.val < 131 then 178 else 179

def bits (i : Fin 180) : Gates := fun j => (mask i).testBit j.val

def nextState (i : Fin 180) (b : Fin 3) : Fin 180 := if b = 0 then low i else if b = 1 then high i else turn i

def advance (i : Fin 132) (b : Fin 3) : Fin 132 := if b = 0 then nextLow i else if b = 1 then nextHigh i else nextTurn i

def firstSign (i : Fin 132) : Bool := bits (rep i) 3

def code (u : List (Fin 3)) : Fin 132 := u.foldl advance (tag 0)

def decode (i : Fin 132) (v : List (Fin 3)) : Bool := firstSign (v.foldl advance i)

end Seeker.Origin188.ThreeCommands
