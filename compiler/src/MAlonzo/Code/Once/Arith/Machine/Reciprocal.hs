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

module MAlonzo.Code.Once.Arith.Machine.Reciprocal where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base

-- Once.Arith.Machine.Reciprocal.reciprocal
d_reciprocal_8 ::
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_reciprocal_8 v0 v1
  = coe d_go_22 (coe v0) (coe v1) (coe v0) (coe (0 :: Integer))
-- Once.Arith.Machine.Reciprocal._.M
d_M_18 :: Integer -> Integer -> Integer -> Integer
d_M_18 v0 v1 v2
  = coe
      addInt (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Data.Nat.Base.du__'47'__318
         (coe
            MAlonzo.Code.Data.Nat.Base.d__'94'__276 (coe (2 :: Integer))
            (coe addInt (coe v0) (coe v2)))
         (coe addInt (coe (1 :: Integer)) (coe v1)))
-- Once.Arith.Machine.Reciprocal._.go
d_go_22 ::
  Integer ->
  Integer ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_22 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_M_18 (coe v0) (coe v1) (coe v3)) (coe v3)
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                   (coe
                      MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                      (mulInt
                         (coe d_M_18 (coe v0) (coe v1) (coe v3))
                         (coe addInt (coe (1 :: Integer)) (coe v1)))
                      (MAlonzo.Code.Data.Nat.Base.d__'94'__276
                         (coe (2 :: Integer)) (coe addInt (coe v0) (coe v3))))
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'94'__276 (coe (2 :: Integer))
                      (coe addInt (coe (1 :: Integer)) (coe v3))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe d_M_18 (coe v0) (coe v1) (coe v3)) (coe v3))
                (coe
                   d_go_22 (coe v0) (coe v1) (coe v4)
                   (coe addInt (coe (1 :: Integer)) (coe v3))))
-- Once.Arith.Machine.Reciprocal.ReciprocalArch
d_ReciprocalArch_30 = ()
data T_ReciprocalArch_30
  = C_constructor_88 (AgdaAny -> AgdaAny -> Bool) Integer AgdaAny
                     AgdaAny AgdaAny (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> Integer -> AgdaAny) (AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> Integer -> AgdaAny)
                     (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.Reg
d_Reg_60 :: T_ReciprocalArch_30 -> ()
d_Reg_60 = erased
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.Ins
d_Ins_62 :: T_ReciprocalArch_30 -> ()
d_Ins_62 = erased
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.eqR
d_eqR_64 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> Bool
d_eqR_64 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.bits
d_bits_66 :: T_ReciprocalArch_30 -> Integer
d_bits_66 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.lo
d_lo_68 :: T_ReciprocalArch_30 -> AgdaAny
d_lo_68 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.hi
d_hi_70 :: T_ReciprocalArch_30 -> AgdaAny
d_hi_70 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.tmp
d_tmp_72 :: T_ReciprocalArch_30 -> AgdaAny
d_tmp_72 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.movR
d_movR_74 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> AgdaAny
d_movR_74 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.movN
d_movN_76 :: T_ReciprocalArch_30 -> AgdaAny -> Integer -> AgdaAny
d_movN_76 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.mulHi
d_mulHi_78 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny
d_mulHi_78 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.subR
d_subR_80 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> AgdaAny
d_subR_80 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.addR
d_addR_82 ::
  T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_addR_82 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.sarN
d_sarN_84 :: T_ReciprocalArch_30 -> AgdaAny -> Integer -> AgdaAny
d_sarN_84 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.ReciprocalArch.mulN
d_mulN_86 ::
  T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_mulN_86 v0
  = case coe v0 of
      C_constructor_88 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.Divide._.Ins
d_Ins_96 :: T_ReciprocalArch_30 -> ()
d_Ins_96 = erased
-- Once.Arith.Machine.Reciprocal.Divide._.Reg
d_Reg_98 :: T_ReciprocalArch_30 -> ()
d_Reg_98 = erased
-- Once.Arith.Machine.Reciprocal.Divide._.addR
d_addR_100 ::
  T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_addR_100 v0 = coe d_addR_82 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.bits
d_bits_102 :: T_ReciprocalArch_30 -> Integer
d_bits_102 v0 = coe d_bits_66 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.eqR
d_eqR_104 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> Bool
d_eqR_104 v0 = coe d_eqR_64 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.hi
d_hi_106 :: T_ReciprocalArch_30 -> AgdaAny
d_hi_106 v0 = coe d_hi_70 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.lo
d_lo_108 :: T_ReciprocalArch_30 -> AgdaAny
d_lo_108 v0 = coe d_lo_68 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.movN
d_movN_110 :: T_ReciprocalArch_30 -> AgdaAny -> Integer -> AgdaAny
d_movN_110 v0 = coe d_movN_76 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.movR
d_movR_112 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> AgdaAny
d_movR_112 v0 = coe d_movR_74 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.mulHi
d_mulHi_114 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny
d_mulHi_114 v0 = coe d_mulHi_78 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.mulN
d_mulN_116 ::
  T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_mulN_116 v0 = coe d_mulN_86 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.sarN
d_sarN_118 :: T_ReciprocalArch_30 -> AgdaAny -> Integer -> AgdaAny
d_sarN_118 v0 = coe d_sarN_84 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.subR
d_subR_120 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> AgdaAny
d_subR_120 v0 = coe d_subR_80 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide._.tmp
d_tmp_122 :: T_ReciprocalArch_30 -> AgdaAny
d_tmp_122 v0 = coe d_tmp_72 (coe v0)
-- Once.Arith.Machine.Reciprocal.Divide.mvR
d_mvR_124 :: T_ReciprocalArch_30 -> AgdaAny -> AgdaAny -> [AgdaAny]
d_mvR_124 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_eqR_64 v0 v1 v2)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe d_movR_74 v0 v1 v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.Arith.Machine.Reciprocal.Divide.sarS
d_sarS_130 ::
  T_ReciprocalArch_30 -> AgdaAny -> Integer -> [AgdaAny]
d_sarS_130 v0 v1 v2
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_sarN_84 v0 v1 v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.Arith.Machine.Reciprocal.Divide.signed
d_signed_138 ::
  T_ReciprocalArch_30 ->
  AgdaAny -> AgdaAny -> AgdaAny -> Integer -> [AgdaAny]
d_signed_138 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe d_movR_74 v0 v2 v3)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            d_sarN_84 v0 v2
            (coe
               MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (d_bits_66 (coe v0))
               (1 :: Integer)))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe d_sarS_130 (coe v0) (coe v1) (coe v4))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe d_subR_80 v0 v1 v2)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.Arith.Machine.Reciprocal.Divide.answer
d_answer_148 ::
  T_ReciprocalArch_30 ->
  AgdaAny ->
  AgdaAny -> AgdaAny -> AgdaAny -> Integer -> Bool -> [AgdaAny]
d_answer_148 v0 v1 v2 v3 v4 v5 v6
  = if coe v6
      then coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_mulN_86 v0 v3 v2 v5)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_eqR_64 v0 v1 v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe d_subR_80 v0 v4 v3)
                   (coe d_mvR_124 (coe v0) (coe v1) (coe v4)))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe d_mvR_124 (coe v0) (coe v1) (coe v4))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe d_subR_80 v0 v1 v3)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      else coe d_mvR_124 (coe v0) (coe v1) (coe v2)
-- Once.Arith.Machine.Reciprocal.Divide.quotient
d_quotient_170 ::
  T_ReciprocalArch_30 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [AgdaAny]
d_quotient_170 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_movN_76 v0 (d_lo_68 (coe v0)) v6)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe d_mulHi_78 v0 v2)
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                      (coe
                         MAlonzo.Code.Data.Nat.Base.d__'94'__276 (coe (2 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (d_bits_66 (coe v0))
                            (1 :: Integer)))
                      (coe v6))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe d_addR_82 v0 (d_lo_68 (coe v0)) (d_hi_70 (coe v0)) v2)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            d_signed_138 (coe v0) (coe d_lo_68 (coe v0)) (coe d_hi_70 (coe v0))
                            (coe v2) (coe v7))
                         (coe
                            d_answer_148 (coe v0) (coe v1) (coe d_lo_68 (coe v0))
                            (coe d_hi_70 (coe v0)) (coe v2) (coe v3) (coe v4))))
                   (coe
                      MAlonzo.Code.Data.List.Base.du__'43''43'__32
                      (coe
                         d_signed_138 (coe v0) (coe d_hi_70 (coe v0)) (coe d_lo_68 (coe v0))
                         (coe v2) (coe v7))
                      (coe
                         d_answer_148 (coe v0) (coe v1) (coe d_hi_70 (coe v0))
                         (coe d_lo_68 (coe v0)) (coe v2) (coe v3) (coe v4)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Reciprocal.Divide.divide
d_divide_184 ::
  T_ReciprocalArch_30 ->
  AgdaAny -> AgdaAny -> Integer -> Bool -> [AgdaAny]
d_divide_184 v0 v1 v2 v3 v4
  = case coe v3 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      1 -> if coe v4
             then coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe d_movN_76 v0 v1 (0 :: Integer))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             else coe d_mvR_124 (coe v0) (coe v1) (coe v2)
      _ -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe d_eqR_64 v0 v2 (d_lo_68 (coe v0)))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe d_eqR_64 v0 v2 (d_hi_70 (coe v0)))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                      (coe d_eqR_64 v0 v1 (d_lo_68 (coe v0)))
                      (coe d_eqR_64 v0 v1 (d_hi_70 (coe v0))))))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_mvR_124 (coe v0) (coe d_tmp_72 (coe v0)) (coe v2))
                (coe
                   d_quotient_170 (coe v0) (coe v1) (coe d_tmp_72 (coe v0)) (coe v3)
                   (coe v4)
                   (coe
                      d_reciprocal_8 (coe d_bits_66 (coe v0))
                      (coe subInt (coe v3) (coe (1 :: Integer))))))
             (coe
                d_quotient_170 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe
                   d_reciprocal_8 (coe d_bits_66 (coe v0))
                   (coe subInt (coe v3) (coe (1 :: Integer)))))
