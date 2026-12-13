{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Spec.ABI where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.Spec.ABI.Layout
import qualified MAlonzo.Code.Once.Spec.Float.Dyadic
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Signature

-- Once.Spec.ABI.Machine
d_Machine_8 a0 = ()
data T_Machine_8
  = C_constructor_32 (AgdaAny -> AgdaAny -> Integer)
                     (AgdaAny -> Integer -> Maybe Integer)
-- Once.Spec.ABI.Machine.State
d_State_22 :: T_Machine_8 -> ()
d_State_22 = erased
-- Once.Spec.ABI.Machine.reg
d_reg_24 :: T_Machine_8 -> AgdaAny -> AgdaAny -> Integer
d_reg_24 v0
  = case coe v0 of
      C_constructor_32 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Machine.load
d_load_26 :: T_Machine_8 -> AgdaAny -> Integer -> Maybe Integer
d_load_26 v0
  = case coe v0 of
      C_constructor_32 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Machine.Resumes
d_Resumes_28 :: T_Machine_8 -> AgdaAny -> AgdaAny -> ()
d_Resumes_28 = erased
-- Once.Spec.ABI.Machine.Owned
d_Owned_30 :: T_Machine_8 -> Integer -> ()
d_Owned_30 = erased
-- Once.Spec.ABI.Convention
d_Convention_36 a0 = ()
data T_Convention_36
  = C_constructor_74 Integer AgdaAny AgdaAny AgdaAny AgdaAny
                     [AgdaAny] Integer Integer
-- Once.Spec.ABI.Convention.word-bytes
d_word'45'bytes_56 :: T_Convention_36 -> Integer
d_word'45'bytes_56 v0
  = case coe v0 of
      C_constructor_74 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Convention.arg
d_arg_58 :: T_Convention_36 -> AgdaAny
d_arg_58 v0
  = case coe v0 of
      C_constructor_74 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Convention.dst
d_dst_60 :: T_Convention_36 -> AgdaAny
d_dst_60 v0
  = case coe v0 of
      C_constructor_74 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Convention.ret
d_ret_62 :: T_Convention_36 -> AgdaAny
d_ret_62 v0
  = case coe v0 of
      C_constructor_74 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Convention.sp
d_sp_64 :: T_Convention_36 -> AgdaAny
d_sp_64 v0
  = case coe v0 of
      C_constructor_74 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Convention.others
d_others_66 :: T_Convention_36 -> [AgdaAny]
d_others_66 v0
  = case coe v0 of
      C_constructor_74 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Convention.call-words
d_call'45'words_68 :: T_Convention_36 -> Integer
d_call'45'words_68 v0
  = case coe v0 of
      C_constructor_74 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Convention.sp-align-words
d_sp'45'align'45'words_70 :: T_Convention_36 -> Integer
d_sp'45'align'45'words_70 v0
  = case coe v0 of
      C_constructor_74 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Convention.preserved
d_preserved_72 :: () -> T_Convention_36 -> [AgdaAny]
d_preserved_72 ~v0 v1 = du_preserved_72 v1
du_preserved_72 :: T_Convention_36 -> [AgdaAny]
du_preserved_72 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe d_sp_64 (coe v0))
      (coe d_others_66 (coe v0))
-- Once.Spec.ABI.Place
d_Place_76 = ()
data T_Place_76 = C_absent_78 | C_in'45'reg_80 | C_by'45'ref_82
-- Once.Spec.ABI.place
d_place_84 ::
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 -> T_Place_76
d_place_84 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Signature.C_unit_8 -> coe C_absent_78
      MAlonzo.Code.Once.Spec.Signature.C_void_10 -> coe C_absent_78
      MAlonzo.Code.Once.Spec.Signature.C_int_12 -> coe C_in'45'reg_80
      MAlonzo.Code.Once.Spec.Signature.C_float_14 -> coe C_in'45'reg_80
      MAlonzo.Code.Once.Spec.Signature.C__'42'__16 v1 v2
        -> coe C_by'45'ref_82
      MAlonzo.Code.Once.Spec.Signature.C__'43'__18 v1 v2
        -> coe C_by'45'ref_82
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.inMemory
d_inMemory_94 :: T_Place_76 -> Integer -> Integer
d_inMemory_94 v0 v1
  = case coe v0 of
      C_absent_78 -> coe (0 :: Integer)
      C_in'45'reg_80 -> coe (0 :: Integer)
      C_by'45'ref_82 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call._.Owned
d_Owned_114 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> ()
d_Owned_114 = erased
-- Once.Spec.ABI.Call._.Resumes
d_Resumes_116 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny -> AgdaAny -> ()
d_Resumes_116 = erased
-- Once.Spec.ABI.Call._.State
d_State_118 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_State_118 = erased
-- Once.Spec.ABI.Call._.load
d_load_120 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny -> Integer -> Maybe Integer
d_load_120 v0 ~v1 ~v2 = du_load_120 v0
du_load_120 :: T_Machine_8 -> AgdaAny -> Integer -> Maybe Integer
du_load_120 v0 = coe d_load_26 (coe v0)
-- Once.Spec.ABI.Call._.reg
d_reg_122 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny -> AgdaAny -> Integer
d_reg_122 v0 ~v1 ~v2 = du_reg_122 v0
du_reg_122 :: T_Machine_8 -> AgdaAny -> AgdaAny -> Integer
du_reg_122 v0 = coe d_reg_24 (coe v0)
-- Once.Spec.ABI.Call._.arg
d_arg_126 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> AgdaAny
d_arg_126 ~v0 v1 ~v2 = du_arg_126 v1
du_arg_126 :: T_Convention_36 -> AgdaAny
du_arg_126 v0 = coe d_arg_58 (coe v0)
-- Once.Spec.ABI.Call._.call-words
d_call'45'words_128 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
d_call'45'words_128 ~v0 v1 ~v2 = du_call'45'words_128 v1
du_call'45'words_128 :: T_Convention_36 -> Integer
du_call'45'words_128 v0 = coe d_call'45'words_68 (coe v0)
-- Once.Spec.ABI.Call._.dst
d_dst_130 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> AgdaAny
d_dst_130 ~v0 v1 ~v2 = du_dst_130 v1
du_dst_130 :: T_Convention_36 -> AgdaAny
du_dst_130 v0 = coe d_dst_60 (coe v0)
-- Once.Spec.ABI.Call._.others
d_others_132 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> [AgdaAny]
d_others_132 ~v0 v1 ~v2 = du_others_132 v1
du_others_132 :: T_Convention_36 -> [AgdaAny]
du_others_132 v0 = coe d_others_66 (coe v0)
-- Once.Spec.ABI.Call._.preserved
d_preserved_134 ::
  () ->
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> [AgdaAny]
d_preserved_134 ~v0 ~v1 v2 ~v3 = du_preserved_134 v2
du_preserved_134 :: T_Convention_36 -> [AgdaAny]
du_preserved_134 v0 = coe du_preserved_72 (coe v0)
-- Once.Spec.ABI.Call._.ret
d_ret_136 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> AgdaAny
d_ret_136 ~v0 v1 ~v2 = du_ret_136 v1
du_ret_136 :: T_Convention_36 -> AgdaAny
du_ret_136 v0 = coe d_ret_62 (coe v0)
-- Once.Spec.ABI.Call._.sp
d_sp_138 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> AgdaAny
d_sp_138 ~v0 v1 ~v2 = du_sp_138 v1
du_sp_138 :: T_Convention_36 -> AgdaAny
du_sp_138 v0 = coe d_sp_64 (coe v0)
-- Once.Spec.ABI.Call._.sp-align-words
d_sp'45'align'45'words_140 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
d_sp'45'align'45'words_140 ~v0 v1 ~v2
  = du_sp'45'align'45'words_140 v1
du_sp'45'align'45'words_140 :: T_Convention_36 -> Integer
du_sp'45'align'45'words_140 v0
  = coe d_sp'45'align'45'words_70 (coe v0)
-- Once.Spec.ABI.Call._.word-bytes
d_word'45'bytes_142 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer
d_word'45'bytes_142 ~v0 v1 ~v2 = du_word'45'bytes_142 v1
du_word'45'bytes_142 :: T_Convention_36 -> Integer
du_word'45'bytes_142 v0 = coe d_word'45'bytes_56 (coe v0)
-- Once.Spec.ABI.Call.F
d_F_144 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30
d_F_144 ~v0 ~v1 v2 = du_F_144 v2
du_F_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Float.Dyadic.T_FloatFormat_30
du_F_144 v0
  = coe MAlonzo.Code.Once.Spec.Numerics.d_float'45'format_16 (coe v0)
-- Once.Spec.ABI.Call.Aligned
d_Aligned_146 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> ()
d_Aligned_146 = erased
-- Once.Spec.ABI.Call.WordsAt
d_WordsAt_154 a0 a1 a2 a3 a4 a5 a6 = ()
data T_WordsAt_154 = C_'91''93'_160 | C__'8759'__168 T_WordsAt_154
-- Once.Spec.ABI.Call.At
d_At_176 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_At_176
  = C_at'45'none_184 | C_at'45'reg_188 |
    C_at'45'mem_192 T_WordsAt_154
-- Once.Spec.ABI.Call._⊩ᵃ_∋_
d__'8873''7491'_'8715'__196 ::
  () ->
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 -> AgdaAny -> ()
d__'8873''7491'_'8715'__196 = erased
-- Once.Spec.ABI.Call._⨾_⊩ʳ_∋_
d__'10814'_'8873''691'_'8715'__208 ::
  () ->
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 -> AgdaAny -> ()
d__'10814'_'8873''691'_'8715'__208 = erased
-- Once.Spec.ABI.Call.Window
d_Window_220 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Window_220 = erased
-- Once.Spec.ABI.Call._∈ʷ_
d__'8712''695'__222 ::
  () ->
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d__'8712''695'__222 = erased
-- Once.Spec.ABI.Call.stack-window
d_stack'45'window_230 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stack'45'window_230 v0 v1 ~v2 v3 v4
  = du_stack'45'window_230 v0 v1 v3 v4
du_stack'45'window_230 ::
  T_Machine_8 ->
  T_Convention_36 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stack'45'window_230 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
         (coe d_reg_24 v0 v3 (d_sp_64 (coe v1)))
         (mulInt
            (coe addInt (coe d_call'45'words_68 (coe v1)) (coe v2))
            (coe d_word'45'bytes_56 (coe v1))))
      (coe addInt (coe d_call'45'words_68 (coe v1)) (coe v2))
-- Once.Spec.ABI.Call.arg-window
d_arg'45'window_236 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_arg'45'window_236 v0 v1 ~v2 v3 v4
  = du_arg'45'window_236 v0 v1 v3 v4
du_arg'45'window_236 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_arg'45'window_236 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe d_reg_24 v0 v3 (d_arg_58 (coe v1)))
      (coe
         d_inMemory_94 (coe d_place_84 (coe v2))
         (coe MAlonzo.Code.Once.Spec.ABI.Layout.d_words_8 (coe v2)))
-- Once.Spec.ABI.Call.dst-window
d_dst'45'window_242 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dst'45'window_242 v0 v1 ~v2 v3 v4
  = du_dst'45'window_242 v0 v1 v3 v4
du_dst'45'window_242 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_dst'45'window_242 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe d_reg_24 v0 v3 (d_dst_60 (coe v1)))
      (coe
         d_inMemory_94 (coe d_place_84 (coe v2))
         (coe MAlonzo.Code.Once.Spec.ABI.Layout.d_words_8 (coe v2)))
-- Once.Spec.ABI.Call.Asks
d_Asks_258 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_Asks_258
  = C_constructor_338 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                      MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                      (Integer ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                      (Integer ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                      (Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny)
                      (Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny)
                      (Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny)
                      (Integer ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
-- Once.Spec.ABI.Call.Asks.argument
d_argument_304 ::
  T_Asks_258 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_argument_304 v0
  = case coe v0 of
      C_constructor_338 v1 v2 v3 v4 v5 v6 v7 v9 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Asks.sp-aligned
d_sp'45'aligned_308 ::
  T_Asks_258 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sp'45'aligned_308 v0
  = case coe v0 of
      C_constructor_338 v1 v2 v3 v4 v5 v6 v7 v9 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Asks.arg-aligned
d_arg'45'aligned_312 ::
  T_Asks_258 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_arg'45'aligned_312 v0
  = case coe v0 of
      C_constructor_338 v1 v2 v3 v4 v5 v6 v7 v9 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Asks.dst-aligned
d_dst'45'aligned_316 ::
  T_Asks_258 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dst'45'aligned_316 v0
  = case coe v0 of
      C_constructor_338 v1 v2 v3 v4 v5 v6 v7 v9 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Asks.stack-own
d_stack'45'own_320 ::
  T_Asks_258 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny
d_stack'45'own_320 v0
  = case coe v0 of
      C_constructor_338 v1 v2 v3 v4 v5 v6 v7 v9 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Asks.arg-own
d_arg'45'own_324 ::
  T_Asks_258 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny
d_arg'45'own_324 v0
  = case coe v0 of
      C_constructor_338 v1 v2 v3 v4 v5 v6 v7 v9 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Asks.dst-own
d_dst'45'own_328 ::
  T_Asks_258 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny
d_dst'45'own_328 v0
  = case coe v0 of
      C_constructor_338 v1 v2 v3 v4 v5 v6 v7 v9 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Asks.arg-apart
d_arg'45'apart_332 ::
  T_Asks_258 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_arg'45'apart_332 = erased
-- Once.Spec.ABI.Call.Asks.dst-apart
d_dst'45'apart_336 ::
  T_Asks_258 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dst'45'apart_336 v0
  = case coe v0 of
      C_constructor_338 v1 v2 v3 v4 v5 v6 v7 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Frame
d_Frame_348 a0 a1 a2 a3 a4 a5 a6 a7 = ()
newtype T_Frame_348 = C_constructor_378 AgdaAny
-- Once.Spec.ABI.Call.Frame.resumes
d_resumes_368 :: T_Frame_348 -> AgdaAny
d_resumes_368 v0
  = case coe v0 of
      C_constructor_378 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Frame.regs
d_regs_372 ::
  T_Frame_348 ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_regs_372 = erased
-- Once.Spec.ABI.Call.Frame.memory
d_memory_376 ::
  T_Frame_348 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_memory_376 = erased
-- Once.Spec.ABI.Call.Outcome
d_Outcome_380 a0 a1 a2 a3 = ()
data T_Outcome_380
  = C_returns_382 AgdaAny | C_halts_384 | C_exhausts_386
-- Once.Spec.ABI.Call.Callee
d_Callee_388 a0 a1 a2 a3 = ()
data T_Callee_388 = C_callee_398 Integer (AgdaAny -> T_Outcome_380)
-- Once.Spec.ABI.Call.Callee.stack
d_stack_394 :: T_Callee_388 -> Integer
d_stack_394 v0
  = case coe v0 of
      C_callee_398 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Callee.run
d_run_396 :: T_Callee_388 -> AgdaAny -> T_Outcome_380
d_run_396 v0
  = case coe v0 of
      C_callee_398 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.Post
d_Post_408 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_Post_408
  = C_answered_422 AgdaAny MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                   T_Frame_348 |
    C_no'45'answer_424 | C_ran'45'out_426
-- Once.Spec.ABI.Call.Tracks
d_Tracks_432 ::
  () ->
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 ->
  (AgdaAny -> AgdaAny -> AgdaAny) -> T_Callee_388 -> ()
d_Tracks_432 = erased
-- Once.Spec.ABI.Call.loadWords
d_loadWords_446 ::
  () ->
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny -> Integer -> Integer -> [Maybe Integer]
d_loadWords_446 ~v0 v1 v2 ~v3 v4 v5 v6
  = du_loadWords_446 v1 v2 v4 v5 v6
du_loadWords_446 ::
  T_Machine_8 ->
  T_Convention_36 -> AgdaAny -> Integer -> Integer -> [Maybe Integer]
du_loadWords_446 v0 v1 v2 v3 v4
  = case coe v4 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v5 = subInt (coe v4) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_load_26 v0 v2 v3)
                (coe
                   du_loadWords_446 (coe v0) (coe v1) (coe v2)
                   (coe addInt (coe d_word'45'bytes_56 (coe v1)) (coe v3)) (coe v5)))
-- Once.Spec.ABI.Call.wordsOf
d_wordsOf_458 ::
  () ->
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny -> T_Place_76 -> Integer -> [Maybe Integer]
d_wordsOf_458 ~v0 v1 v2 ~v3 v4 v5 v6
  = du_wordsOf_458 v1 v2 v4 v5 v6
du_wordsOf_458 ::
  T_Machine_8 ->
  T_Convention_36 ->
  AgdaAny -> T_Place_76 -> Integer -> [Maybe Integer]
du_wordsOf_458 v0 v1 v2 v3 v4
  = case coe v3 of
      C_absent_78 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_in'45'reg_80
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe d_reg_24 v0 v2 (d_arg_58 (coe v1))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      C_by'45'ref_82
        -> coe
             du_loadWords_446 (coe v0) (coe v1) (coe v2)
             (coe d_reg_24 v0 v2 (d_arg_58 (coe v1))) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Spec.ABI.Call.decode-arg
d_decode'45'arg_474 ::
  () ->
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 -> Maybe AgdaAny
d_decode'45'arg_474 ~v0 v1 v2 v3 v4 v5
  = du_decode'45'arg_474 v1 v2 v3 v4 v5
du_decode'45'arg_474 ::
  T_Machine_8 ->
  T_Convention_36 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  AgdaAny ->
  MAlonzo.Code.Once.Spec.Signature.T_BTy_6 -> Maybe AgdaAny
du_decode'45'arg_474 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_map_64
      (\ v5 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v5))
      (MAlonzo.Code.Once.Spec.ABI.Layout.d_readWords_146
         (coe MAlonzo.Code.Once.Spec.Numerics.d_float'45'format_16 (coe v2))
         (coe v4)
         (coe
            du_wordsOf_458 (coe v0) (coe v1) (coe v3) (coe d_place_84 (coe v4))
            (coe MAlonzo.Code.Once.Spec.ABI.Layout.d_words_8 (coe v4))))
