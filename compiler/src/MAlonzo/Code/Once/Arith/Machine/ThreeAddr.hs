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

module MAlonzo.Code.Once.Arith.Machine.ThreeAddr where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.All.Properties
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Machine.Chain
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch
d_ThreeAddrArch_8 = ()
data T_ThreeAddrArch_8
  = C_constructor_82 (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                     (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> Integer -> AgdaAny)
                     (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
                      AgdaAny -> AgdaAny -> AgdaAny -> [AgdaAny])
                     (AgdaAny -> AgdaAny -> AgdaAny) AgdaAny AgdaAny AgdaAny Integer
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.Reg
d_Reg_46 :: T_ThreeAddrArch_8 -> ()
d_Reg_46 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.Ins
d_Ins_48 :: T_ThreeAddrArch_8 -> ()
d_Ins_48 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.eqR
d_eqR_50 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_50 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.addR
d_addR_52 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_addR_52 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.subR
d_subR_54 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_subR_54 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.addN
d_addN_56 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_addN_56 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.subN
d_subN_58 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_subN_58 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.mulR
d_mulR_60 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_mulR_60 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.shlN
d_shlN_62 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_shlN_62 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.divR
d_divR_64 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_divR_64 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.remR
d_remR_66 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_remR_66 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.liN
d_liN_68 :: T_ThreeAddrArch_8 -> AgdaAny -> Integer -> AgdaAny
d_liN_68 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.cmpR
d_cmpR_70 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  AgdaAny -> AgdaAny -> AgdaAny -> [AgdaAny]
d_cmpR_70 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.mvR
d_mvR_72 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mvR_72 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.trapI
d_trapI_74 :: T_ThreeAddrArch_8 -> AgdaAny
d_trapI_74 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.spare
d_spare_76 :: T_ThreeAddrArch_8 -> AgdaAny
d_spare_76 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.spareL
d_spareL_78 :: T_ThreeAddrArch_8 -> AgdaAny
d_spareL_78 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v17
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.imm-bound
d_imm'45'bound_80 :: T_ThreeAddrArch_8 -> Integer
d_imm'45'bound_80 v0
  = case coe v0 of
      C_constructor_82 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.Factor
d_Factor_84 = ()
data T_Factor_84
  = C_pow_86 Integer | C_pow'43'1_88 Integer | C_other_90
-- Once.Arith.Machine.ThreeAddr.factor
d_factor_92 :: Integer -> T_Factor_84
d_factor_92 v0
  = let v1 = coe C_other_90 in
    coe
      (case coe v0 of
         2 -> coe C_pow_86 (coe (1 :: Integer))
         3 -> coe C_pow'43'1_88 (coe (1 :: Integer))
         4 -> coe C_pow_86 (coe (2 :: Integer))
         5 -> coe C_pow'43'1_88 (coe (2 :: Integer))
         8 -> coe C_pow_86 (coe (3 :: Integer))
         9 -> coe C_pow'43'1_88 (coe (3 :: Integer))
         _ | coe geqInt (coe v0) (coe (9 :: Integer)) -> coe v1
         7 -> coe v1
         6 -> coe v1
         1 -> coe v1
         _ -> coe v1)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.Ins
d_Ins_102 :: T_ThreeAddrArch_8 -> ()
d_Ins_102 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.Reg
d_Reg_104 :: T_ThreeAddrArch_8 -> ()
d_Reg_104 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.addN
d_addN_106 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_addN_106 v0 = coe d_addN_56 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.addR
d_addR_108 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_addR_108 v0 = coe d_addR_52 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.cmpR
d_cmpR_110 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  AgdaAny -> AgdaAny -> AgdaAny -> [AgdaAny]
d_cmpR_110 v0 = coe d_cmpR_70 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.divR
d_divR_112 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_divR_112 v0 = coe d_divR_64 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.eqR
d_eqR_114 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_114 v0 = coe d_eqR_50 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.imm-bound
d_imm'45'bound_116 :: T_ThreeAddrArch_8 -> Integer
d_imm'45'bound_116 v0 = coe d_imm'45'bound_80 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.liN
d_liN_118 :: T_ThreeAddrArch_8 -> AgdaAny -> Integer -> AgdaAny
d_liN_118 v0 = coe d_liN_68 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.mulR
d_mulR_120 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_mulR_120 v0 = coe d_mulR_60 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.mvR
d_mvR_122 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mvR_122 v0 = coe d_mvR_72 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.remR
d_remR_124 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_remR_124 v0 = coe d_remR_66 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.shlN
d_shlN_126 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_shlN_126 v0 = coe d_shlN_62 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.spare
d_spare_128 :: T_ThreeAddrArch_8 -> AgdaAny
d_spare_128 v0 = coe d_spare_76 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.spareL
d_spareL_130 :: T_ThreeAddrArch_8 -> AgdaAny
d_spareL_130 v0 = coe d_spareL_78 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.subN
d_subN_132 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_subN_132 v0 = coe d_subN_58 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.subR
d_subR_134 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_subR_134 v0 = coe d_subR_54 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.trapI
d_trapI_136 :: T_ThreeAddrArch_8 -> AgdaAny
d_trapI_136 v0 = coe d_trapI_74 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Opnd
d_Opnd_138 a0 = ()
data T_Opnd_138 = C_rg_140 AgdaAny | C_li_142 Integer
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.nth
d_nth_144 ::
  T_ThreeAddrArch_8 -> [T_Opnd_138] -> Integer -> T_Opnd_138
d_nth_144 v0 v1 v2
  = case coe v1 of
      [] -> coe C_rg_140 (coe d_spare_76 (coe v0))
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_nth_144 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opnd
d_opnd_158 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 -> T_Opnd_138
d_opnd_158 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_24 v3
        -> coe d_nth_144 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_26 v3
        -> coe C_li_142 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.readsO
d_readsO_168 :: T_ThreeAddrArch_8 -> T_Opnd_138 -> AgdaAny -> Bool
d_readsO_168 v0 v1 v2
  = case coe v1 of
      C_rg_140 v3 -> coe d_eqR_50 v0 v3 v2
      C_li_142 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.readsR
d_readsR_178 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_178 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe
                       d_readsO_168 (coe v0) (coe d_opnd_158 (coe v0) (coe v1) (coe v7))
                       (coe v2))
                    (coe d_readsR_178 (coe v0) (coe v1) (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opR
d_opR_192 ::
  T_ThreeAddrArch_8 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  AgdaAny -> [AgdaAny]
d_opR_192 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_addR_52 v0 v1 v2 v4)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_subR_54 v0 v1 v2 v4)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_mulR_60 v0 v1 v2 v4)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cdiv_16
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_divR_64 v0 v1 v2 v4)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_crem_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_remR_66 v0 v1 v2 v4)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_ccmp_20 v5
        -> coe d_cmpR_70 v0 v5 v1 v2 v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.viaL
d_viaL_232 ::
  T_ThreeAddrArch_8 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  Integer -> [AgdaAny]
d_viaL_232 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe d_liN_68 v0 (d_spareL_78 (coe v0)) v4)
      (coe
         d_opR_192 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe d_spareL_78 (coe v0)))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.mulL
d_mulL_242 ::
  T_ThreeAddrArch_8 ->
  AgdaAny -> AgdaAny -> Integer -> T_Factor_84 -> [AgdaAny]
d_mulL_242 v0 v1 v2 v3 v4
  = case coe v4 of
      C_pow_86 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_shlN_62 v0 v1 v2 v5)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      C_pow'43'1_88 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_shlN_62 v0 (d_spareL_78 (coe v0)) v2 v5)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_addR_52 v0 v1 (d_spareL_78 (coe v0)) v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      C_other_90
        -> coe
             d_viaL_232 (coe v0) (coe v1) (coe v2)
             (coe MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opN
d_opN_266 ::
  T_ThreeAddrArch_8 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  Integer -> [AgdaAny]
d_opN_266 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe ltInt (coe v4) (coe d_imm'45'bound_80 (coe v0)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_addN_56 v0 v1 v2 v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe d_viaL_232 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe ltInt (coe v4) (coe d_imm'45'bound_80 (coe v0)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_subN_58 v0 v1 v2 v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe d_viaL_232 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
        -> coe
             d_mulL_242 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe d_factor_92 (coe v4))
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cdiv_16
        -> coe d_viaL_232 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_crem_18
        -> coe d_viaL_232 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_ccmp_20 v5
        -> coe d_viaL_232 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opOn
d_opOn_306 ::
  T_ThreeAddrArch_8 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  T_Opnd_138 -> [AgdaAny]
d_opOn_306 v0 v1 v2 v3 v4
  = case coe v4 of
      C_rg_140 v5
        -> coe d_opR_192 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
      C_li_142 v5
        -> coe d_opN_266 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opsOn
d_opsOn_324 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_opsOn_324 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       d_opOn_306 (coe v0) (coe v2) (coe v2) (coe v6)
                       (coe d_opnd_158 (coe v0) (coe v1) (coe v7)))
                    (coe d_opsOn_324 (coe v0) (coe v1) (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.mvIn
d_mvIn_340 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> [AgdaAny]
d_mvIn_340 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_eqR_50 v0 v2 v1)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe d_mvR_72 v0 v1 v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.firstC
d_firstC_346 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  AgdaAny ->
  T_Opnd_138 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_firstC_346 v0 v1 v2 v3 v4
  = case coe v3 of
      C_rg_140 v5
        -> case coe v4 of
             [] -> coe d_mvIn_340 (coe v0) (coe v2) (coe v5)
             (:) v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              d_opOn_306 (coe v0) (coe v2) (coe v5) (coe v8)
                              (coe d_opnd_158 (coe v0) (coe v1) (coe v9)))
                           (coe d_opsOn_324 (coe v0) (coe v1) (coe v2) (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_li_142 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_liN_68 v0 v2 v5)
             (coe d_opsOn_324 (coe v0) (coe v1) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.laterR
d_laterR_374 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  AgdaAny ->
  T_Opnd_138 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_laterR_374 v0 v1 v2 v3 v4
  = case coe v3 of
      C_rg_140 v5
        -> case coe v4 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v6 v7 -> coe d_readsR_178 (coe v0) (coe v1) (coe v2) (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_li_142 v5 -> coe d_readsR_178 (coe v0) (coe v1) (coe v2) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.chainInto
d_chainInto_400 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> [AgdaAny]
d_chainInto_400 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                d_firstC_346 (coe v0) (coe v1) (coe v3)
                (coe d_opnd_158 (coe v0) (coe v1) (coe v5)) (coe v6))
             (coe d_mvIn_340 (coe v0) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.chainCode
d_chainCode_412 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> [AgdaAny]
d_chainCode_412 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 v4 v5
        -> coe
             d_chainInto_400 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   d_laterR_374 (coe v0) (coe v1) (coe v2)
                   (coe d_opnd_158 (coe v0) (coe v1) (coe v4)) (coe v5))
                (coe d_spare_76 (coe v0)) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.isChain
d_isChain_422 ::
  T_ThreeAddrArch_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> Bool
d_isChain_422 ~v0 v1 = du_isChain_422 v1
du_isChain_422 ::
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> Bool
du_isChain_422 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.inlineL
d_inlineL_428 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_inlineL_428 v0 ~v1 ~v2 v3 v4 = du_inlineL_428 v0 v3 v4
du_inlineL_428 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
du_inlineL_428 v0 v1 v2
  = coe
      du_isChain_422
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_178
         (coe d_imm'45'bound_80 (coe v0)) (coe v2)
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.inline?
d_inline'63'_438 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline'63'_438 v0 ~v1 ~v2 v3 = du_inline'63'_438 v0 v3
du_inline'63'_438 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inline'63'_438 v0 v1
  = coe
      du_inlineL_428 (coe v0) (coe v1)
      (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.litsOf
d_litsOf_444 ::
  T_ThreeAddrArch_8 -> [T_Opnd_138] -> Integer -> Maybe Integer
d_litsOf_444 ~v0 v1 v2 = du_litsOf_444 v1 v2
du_litsOf_444 :: [T_Opnd_138] -> Integer -> Maybe Integer
du_litsOf_444 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             C_rg_140 v4
               -> case coe v1 of
                    0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                         coe (coe du_litsOf_444 (coe v3) (coe v5))
             C_li_142 v4
               -> case coe v1 of
                    0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                    _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                         coe (coe du_litsOf_444 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.codeOr
d_codeOr_468 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> [AgdaAny]
d_codeOr_468 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe d_chainCode_412 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_trapI_74 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.rsigop
d_rsigop_484 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [T_Opnd_138] -> AgdaAny -> [AgdaAny]
d_rsigop_484 v0 ~v1 ~v2 v3 v4 v5 = du_rsigop_484 v0 v3 v4 v5
du_rsigop_484 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [T_Opnd_138] -> AgdaAny -> [AgdaAny]
du_rsigop_484 v0 v1 v2 v3
  = coe
      d_codeOr_468 (coe v0) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_178
         (coe d_imm'45'bound_80 (coe v0)) (coe du_litsOf_444 (coe v2))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each
d_Each_494 a0 a1 = ()
data T_Each_494
  = C_constructor_674 (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                      (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                      (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                      (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                      (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                      (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                      (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                      (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                      (AgdaAny -> Integer -> AgdaAny) (AgdaAny -> AgdaAny -> AgdaAny)
                      AgdaAny
                      (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
                       AgdaAny ->
                       AgdaAny ->
                       AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.par
d_par_592 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_par_592 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.psr
d_psr_600 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_psr_600 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.pmr
d_pmr_608 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_pmr_608 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.pdr
d_pdr_616 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_pdr_616 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.prr
d_prr_624 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_prr_624 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.pan
d_pan_632 :: T_Each_494 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_pan_632 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.psn
d_psn_640 :: T_Each_494 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_psn_640 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.psh
d_psh_648 :: T_Each_494 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_psh_648 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.pli
d_pli_654 :: T_Each_494 -> AgdaAny -> Integer -> AgdaAny
d_pli_654 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.pmv
d_pmv_660 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny
d_pmv_660 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.pt
d_pt_662 :: T_Each_494 -> AgdaAny
d_pt_662 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Each.pcm
d_pcm_672 ::
  T_Each_494 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_pcm_672 v0
  = case coe v0 of
      C_constructor_674 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.pan
d_pan_684 :: T_Each_494 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_pan_684 v0 = coe d_pan_632 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.par
d_par_686 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_par_686 v0 = coe d_par_592 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.pcm
d_pcm_688 ::
  T_Each_494 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_pcm_688 v0 = coe d_pcm_672 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.pdr
d_pdr_690 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_pdr_690 v0 = coe d_pdr_616 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.pli
d_pli_692 :: T_Each_494 -> AgdaAny -> Integer -> AgdaAny
d_pli_692 v0 = coe d_pli_654 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.pmr
d_pmr_694 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_pmr_694 v0 = coe d_pmr_608 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.pmv
d_pmv_696 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny
d_pmv_696 v0 = coe d_pmv_660 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.prr
d_prr_698 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_prr_698 v0 = coe d_prr_624 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.psh
d_psh_700 :: T_Each_494 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_psh_700 v0 = coe d_psh_648 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.psn
d_psn_702 :: T_Each_494 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_psn_702 v0 = coe d_psn_640 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.psr
d_psr_704 :: T_Each_494 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_psr_704 v0 = coe d_psr_600 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.pt
d_pt_706 :: T_Each_494 -> AgdaAny
d_pt_706 v0 = coe d_pt_662 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.either
d_either_714 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  Bool ->
  [AgdaAny] ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_either_714 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 = du_either_714 v3 v6 v7
du_either_714 ::
  Bool ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_either_714 v0 v1 v2 = if coe v0 then coe v1 else coe v2
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.mvIn-all
d_mvIn'45'all_728 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_mvIn'45'all_728 v0 ~v1 v2 v3 v4 = du_mvIn'45'all_728 v0 v2 v3 v4
du_mvIn'45'all_728 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_mvIn'45'all_728 v0 v1 v2 v3
  = coe
      du_either_714 (coe d_eqR_50 v0 v3 v2)
      (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
         (coe d_pmv_660 v1 v2 v3)
         (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.opR-all
d_opR'45'all_742 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opR'45'all_742 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_opR'45'all_742 v2 v3 v4 v5 v6
du_opR'45'all_742 ::
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opR'45'all_742 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe d_par_592 v0 v1 v2 v4)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe d_psr_600 v0 v1 v2 v4)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe d_pmr_608 v0 v1 v2 v4)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cdiv_16
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe d_pdr_616 v0 v1 v2 v4)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_crem_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe d_prr_624 v0 v1 v2 v4)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_ccmp_20 v5
        -> coe d_pcm_672 v0 v5 v1 v2 v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.viaL-all
d_viaL'45'all_790 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_viaL'45'all_790 v0 ~v1 v2 v3 v4 v5 v6
  = du_viaL'45'all_790 v0 v2 v3 v4 v5 v6
du_viaL'45'all_790 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_viaL'45'all_790 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
      (coe d_pli_654 v1 (d_spareL_78 (coe v0)) v5)
      (coe
         du_opR'45'all_742 (coe v1) (coe v2) (coe v3) (coe v4)
         (coe d_spareL_78 (coe v0)))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.mulL-all
d_mulL'45'all_808 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  T_Factor_84 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_mulL'45'all_808 v0 ~v1 v2 v3 v4 v5 v6
  = du_mulL'45'all_808 v0 v2 v3 v4 v5 v6
du_mulL'45'all_808 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  T_Factor_84 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_mulL'45'all_808 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_pow_86 v6
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe d_psh_648 v1 v2 v3 v6)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      C_pow'43'1_88 v6
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe d_psh_648 v1 (d_spareL_78 (coe v0)) v3 v6)
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                (coe d_par_592 v1 v2 (d_spareL_78 (coe v0)) v3)
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
      C_other_90
        -> coe
             du_viaL'45'all_790 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.opN-all
d_opN'45'all_840 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opN'45'all_840 v0 ~v1 v2 v3 v4 v5 v6
  = du_opN'45'all_840 v0 v2 v3 v4 v5 v6
du_opN'45'all_840 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opN'45'all_840 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
        -> coe
             du_either_714 (coe ltInt (coe v5) (coe d_imm'45'bound_80 (coe v0)))
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                (coe d_pan_632 v1 v2 v3 v5)
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
             (coe
                du_viaL'45'all_790 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5))
      MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
        -> coe
             du_either_714 (coe ltInt (coe v5) (coe d_imm'45'bound_80 (coe v0)))
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                (coe d_psn_640 v1 v2 v3 v5)
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
             (coe
                du_viaL'45'all_790 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5))
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
        -> coe
             du_mulL'45'all_808 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe d_factor_92 (coe v5))
      MAlonzo.Code.Once.Arith.Machine.Chain.C_cdiv_16
        -> coe
             du_viaL'45'all_790 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_crem_18
        -> coe
             du_viaL'45'all_790 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_ccmp_20 v6
        -> coe
             du_viaL'45'all_790 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.opOn-all
d_opOn'45'all_888 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  T_Opnd_138 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opOn'45'all_888 v0 ~v1 v2 v3 v4 v5 v6
  = du_opOn'45'all_888 v0 v2 v3 v4 v5 v6
du_opOn'45'all_888 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  T_Opnd_138 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opOn'45'all_888 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_rg_140 v6
        -> coe
             du_opR'45'all_742 (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
      C_li_142 v6
        -> coe
             du_opN'45'all_840 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.opsOn-all
d_opsOn'45'all_912 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opsOn'45'all_912 v0 ~v1 v2 v3 v4 v5
  = du_opsOn'45'all_912 v0 v2 v3 v4 v5
du_opsOn'45'all_912 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opsOn'45'all_912 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v5 v6
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                    (coe
                       d_opOn_306 (coe v0) (coe v3) (coe v3) (coe v7)
                       (coe d_opnd_158 (coe v0) (coe v2) (coe v8)))
                    (coe
                       du_opOn'45'all_888 (coe v0) (coe v1) (coe v3) (coe v3) (coe v7)
                       (coe d_opnd_158 (coe v0) (coe v2) (coe v8)))
                    (coe
                       du_opsOn'45'all_912 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.firstC-all
d_firstC'45'all_936 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  T_Opnd_138 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_firstC'45'all_936 v0 ~v1 v2 v3 v4 v5 v6
  = du_firstC'45'all_936 v0 v2 v3 v4 v5 v6
du_firstC'45'all_936 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  T_Opnd_138 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_firstC'45'all_936 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      C_rg_140 v6
        -> case coe v5 of
             [] -> coe du_mvIn'45'all_728 (coe v0) (coe v1) (coe v3) (coe v6)
             (:) v7 v8
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                           (coe
                              d_opOn_306 (coe v0) (coe v3) (coe v6) (coe v9)
                              (coe d_opnd_158 (coe v0) (coe v2) (coe v10)))
                           (coe
                              du_opOn'45'all_888 (coe v0) (coe v1) (coe v3) (coe v6) (coe v9)
                              (coe d_opnd_158 (coe v0) (coe v2) (coe v10)))
                           (coe
                              du_opsOn'45'all_912 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_li_142 v6
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe d_pli_654 v1 v3 v6)
             (coe
                du_opsOn'45'all_912 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.chainCode-all
d_chainCode'45'all_970 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_chainCode'45'all_970 v0 ~v1 v2 v3 v4 v5
  = du_chainCode'45'all_970 v0 v2 v3 v4 v5
du_chainCode'45'all_970 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_chainCode'45'all_970 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
             (coe
                d_firstC_346 (coe v0) (coe v2)
                (coe du_t_984 (coe v0) (coe v2) (coe v3) (coe v5) (coe v6))
                (coe d_opnd_158 (coe v0) (coe v2) (coe v5)) (coe v6))
             (coe
                du_firstC'45'all_936 (coe v0) (coe v1) (coe v2)
                (coe du_t_984 (coe v0) (coe v2) (coe v3) (coe v5) (coe v6))
                (coe d_opnd_158 (coe v0) (coe v2) (coe v5)) (coe v6))
             (coe
                du_mvIn'45'all_728 (coe v0) (coe v1) (coe v3)
                (coe du_t_984 (coe v0) (coe v2) (coe v3) (coe v5) (coe v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.t
d_t_984 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
d_t_984 v0 ~v1 ~v2 v3 v4 v5 v6 = du_t_984 v0 v3 v4 v5 v6
du_t_984 ::
  T_ThreeAddrArch_8 ->
  [T_Opnd_138] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
du_t_984 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_laterR_374 (coe v0) (coe v1) (coe v2)
         (coe d_opnd_158 (coe v0) (coe v1) (coe v3)) (coe v4))
      (coe d_spare_76 (coe v0)) (coe v2)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.codeOr-all
d_codeOr'45'all_992 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_codeOr'45'all_992 v0 ~v1 v2 v3 v4 v5
  = du_codeOr'45'all_992 v0 v2 v3 v4 v5
du_codeOr'45'all_992 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  [T_Opnd_138] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_codeOr'45'all_992 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_chainCode'45'all_970 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (d_pt_662 (coe v1))
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.rsigop-all
d_rsigop'45'all_1014 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  T_Each_494 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [T_Opnd_138] ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_rsigop'45'all_1014 v0 ~v1 v2 ~v3 ~v4 v5 v6 v7
  = du_rsigop'45'all_1014 v0 v2 v5 v6 v7
du_rsigop'45'all_1014 ::
  T_ThreeAddrArch_8 ->
  T_Each_494 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [T_Opnd_138] ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_rsigop'45'all_1014 v0 v1 v2 v3 v4
  = coe
      du_codeOr'45'all_992 (coe v0) (coe v1) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_178
         (coe d_imm'45'bound_80 (coe v0)) (coe du_litsOf_444 (coe v3))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v2)))
