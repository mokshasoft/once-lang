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

module MAlonzo.Code.Once.Arith.Machine.TwoAddr where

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

-- Once.Arith.Machine.TwoAddr.TwoAddrArch
d_TwoAddrArch_8 = ()
data T_TwoAddrArch_8
  = C_constructor_82 (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny) (Integer -> AgdaAny)
                     (AgdaAny -> Maybe AgdaAny) (AgdaAny -> Maybe Integer)
                     (AgdaAny -> AgdaAny -> Bool) (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny) (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> Integer -> Bool -> [AgdaAny])
                     (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
                      AgdaAny -> AgdaAny -> [AgdaAny])
                     AgdaAny AgdaAny Integer
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Reg
d_Reg_46 :: T_TwoAddrArch_8 -> ()
d_Reg_46 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Opnd
d_Opnd_48 :: T_TwoAddrArch_8 -> ()
d_Opnd_48 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Ins
d_Ins_50 :: T_TwoAddrArch_8 -> ()
d_Ins_50 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.eqR
d_eqR_52 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_52 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.regO
d_regO_54 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny
d_regO_54 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.immO
d_immO_56 :: T_TwoAddrArch_8 -> Integer -> AgdaAny
d_immO_56 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.regOf
d_regOf_58 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny
d_regOf_58 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.immOf
d_immOf_60 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe Integer
d_immOf_60 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.readsO
d_readsO_62 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_readsO_62 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.movI
d_movI_64 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_movI_64 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.addI
d_addI_66 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_addI_66 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.subI
d_subI_68 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_subI_68 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.mulI
d_mulI_70 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mulI_70 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.divI
d_divI_72 ::
  T_TwoAddrArch_8 -> AgdaAny -> Integer -> Bool -> [AgdaAny]
d_divI_72 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.cmpI
d_cmpI_74 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  AgdaAny -> AgdaAny -> [AgdaAny]
d_cmpI_74 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.trapI
d_trapI_76 :: T_TwoAddrArch_8 -> AgdaAny
d_trapI_76 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.spare
d_spare_78 :: T_TwoAddrArch_8 -> AgdaAny
d_spare_78 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v17
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.imm-bound
d_imm'45'bound_80 :: T_TwoAddrArch_8 -> Integer
d_imm'45'bound_80 v0
  = case coe v0 of
      C_constructor_82 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
        -> coe v18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Ins
d_Ins_90 :: T_TwoAddrArch_8 -> ()
d_Ins_90 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Opnd
d_Opnd_92 :: T_TwoAddrArch_8 -> ()
d_Opnd_92 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Reg
d_Reg_94 :: T_TwoAddrArch_8 -> ()
d_Reg_94 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.addI
d_addI_96 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_addI_96 v0 = coe d_addI_66 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.cmpI
d_cmpI_98 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  AgdaAny -> AgdaAny -> [AgdaAny]
d_cmpI_98 v0 = coe d_cmpI_74 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.divI
d_divI_100 ::
  T_TwoAddrArch_8 -> AgdaAny -> Integer -> Bool -> [AgdaAny]
d_divI_100 v0 = coe d_divI_72 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.eqR
d_eqR_102 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_102 v0 = coe d_eqR_52 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.imm-bound
d_imm'45'bound_104 :: T_TwoAddrArch_8 -> Integer
d_imm'45'bound_104 v0 = coe d_imm'45'bound_80 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.immO
d_immO_106 :: T_TwoAddrArch_8 -> Integer -> AgdaAny
d_immO_106 v0 = coe d_immO_56 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.immOf
d_immOf_108 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe Integer
d_immOf_108 v0 = coe d_immOf_60 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.movI
d_movI_110 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_movI_110 v0 = coe d_movI_64 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.mulI
d_mulI_112 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mulI_112 v0 = coe d_mulI_70 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.readsO
d_readsO_114 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_readsO_114 v0 = coe d_readsO_62 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.regO
d_regO_116 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny
d_regO_116 v0 = coe d_regO_54 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.regOf
d_regOf_118 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny
d_regOf_118 v0 = coe d_regOf_58 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.spare
d_spare_120 :: T_TwoAddrArch_8 -> AgdaAny
d_spare_120 v0 = coe d_spare_78 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.subI
d_subI_122 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_subI_122 v0 = coe d_subI_68 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.trapI
d_trapI_124 :: T_TwoAddrArch_8 -> AgdaAny
d_trapI_124 v0 = coe d_trapI_76 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr.nth
d_nth_126 :: T_TwoAddrArch_8 -> [AgdaAny] -> Integer -> AgdaAny
d_nth_126 v0 v1 v2
  = case coe v1 of
      [] -> coe d_regO_54 v0 (d_spare_78 (coe v0))
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_nth_126 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.opnd
d_opnd_140 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 -> AgdaAny
d_opnd_140 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_24 v3
        -> coe d_nth_126 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_26 v3
        -> coe d_immO_56 v0 v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readsL
d_readsL_150 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 -> Bool
d_readsL_150 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_24 v4
        -> coe d_readsO_62 v0 (d_nth_126 (coe v0) (coe v1) (coe v4)) v2
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_26 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readsR
d_readsR_164 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_164 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe d_readsL_150 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe d_readsR_164 (coe v0) (coe v1) (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.swap1
d_swap1_178 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28
d_swap1_178 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe d_readsL_150 (coe v0) (coe v1) (coe v2) (coe v5))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe d_readsL_150 (coe v0) (coe v1) (coe v2) (coe v4))))
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 (coe v5)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 (coe v4)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v5))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.swap
d_swap_190 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28
d_swap_190 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 v4 v5
        -> case coe v5 of
             (:) v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> case coe v8 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                             -> case coe v7 of
                                  []
                                    -> coe
                                         d_swap1_178 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                                         (coe v9)
                                  _ -> coe v3
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                             -> case coe v7 of
                                  []
                                    -> coe
                                         d_swap1_178 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                                         (coe v9)
                                  _ -> coe v3
                           _ -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.movReg
d_movReg_214 ::
  T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny -> AgdaAny -> [AgdaAny]
d_movReg_214 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_eqR_52 v0 v4 v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_movI_64 v0 (coe d_regO_54 v0 v1) v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_movI_64 v0 (coe d_regO_54 v0 v1) v3)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.movIn
d_movIn_226 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> [AgdaAny]
d_movIn_226 v0 v1 v2
  = coe
      d_movReg_214 (coe v0) (coe v1) (coe d_regOf_58 v0 v2) (coe v2)
-- Once.Arith.Machine.TwoAddr.TwoAddr.opsCode
d_opsCode_232 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_opsCode_232 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              d_addI_66 v0 (coe d_regO_54 v0 v2)
                              (d_opnd_140 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_232 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              d_subI_68 v0 (coe d_regO_54 v0 v2)
                              (d_opnd_140 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_232 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_mulI_70 v0 v2 (d_opnd_140 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_232 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cdiv_16
                      -> case coe v7 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_24 v8
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe d_trapI_76 (coe v0))
                                  (coe d_opsCode_232 (coe v0) (coe v1) (coe v2) (coe v5))
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_26 v8
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     d_divI_72 v0 v2 v8
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                                  (coe d_opsCode_232 (coe v0) (coe v1) (coe v2) (coe v5))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_crem_18
                      -> case coe v7 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_24 v8
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe d_trapI_76 (coe v0))
                                  (coe d_opsCode_232 (coe v0) (coe v1) (coe v2) (coe v5))
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_26 v8
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     d_divI_72 v0 v2 v8
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                                  (coe d_opsCode_232 (coe v0) (coe v1) (coe v2) (coe v5))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_ccmp_20 v8
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe d_cmpI_74 v0 v8 v2 (d_opnd_140 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_232 (coe v0) (coe v1) (coe v2) (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainInto
d_chainInto_304 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> [AgdaAny]
d_chainInto_304 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                d_movIn_226 (coe v0) (coe v3)
                (coe d_opnd_140 (coe v0) (coe v1) (coe v5)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_opsCode_232 (coe v0) (coe v1) (coe v3) (coe v6))
                (coe d_movIn_226 (coe v0) (coe v2) (coe d_regO_54 v0 v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.past1
d_past1_316 ::
  T_TwoAddrArch_8 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_past1_316 ~v0 v1 = du_past1_316 v1
du_past1_316 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_past1_316 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readLate
d_readLate_320 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readLate_320 v0 v1 v2 v3 v4
  = coe
      d_readsR_164 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe d_readsL_150 (coe v0) (coe v1) (coe v2) (coe v3))
         (coe du_past1_316 (coe v4)) (coe v4))
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainSwapped
d_chainSwapped_330 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> [AgdaAny]
d_chainSwapped_330 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 v4 v5
        -> coe
             d_chainInto_304 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_readLate_320 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5))
                (coe d_spare_78 (coe v0)) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainCode
d_chainCode_340 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> [AgdaAny]
d_chainCode_340 v0 v1 v2 v3
  = coe
      d_chainSwapped_330 (coe v0) (coe v1) (coe v2)
      (coe d_swap_190 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.Arith.Machine.TwoAddr.TwoAddr.isChain
d_isChain_348 ::
  T_TwoAddrArch_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> Bool
d_isChain_348 ~v0 v1 = du_isChain_348 v1
du_isChain_348 ::
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> Bool
du_isChain_348 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.inline?
d_inline'63'_354 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline'63'_354 v0 ~v1 ~v2 v3 = du_inline'63'_354 v0 v3
du_inline'63'_354 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inline'63'_354 v0 v1
  = coe
      MAlonzo.Code.Once.Arith.Machine.Chain.d_safeDiv_104
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_194
         (d_imm'45'bound_80 (coe v0))
         (MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.inlineL
d_inlineL_362 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_inlineL_362 v0 ~v1 ~v2 v3 v4 = du_inlineL_362 v0 v3 v4
du_inlineL_362 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
du_inlineL_362 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Arith.Machine.Chain.d_safeDiv_104
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_178
         (coe d_imm'45'bound_80 (coe v0)) (coe v2)
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.killsL
d_killsL_372 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_killsL_372 v0 ~v1 ~v2 v3 v4 = du_killsL_372 v0 v3 v4
du_killsL_372 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
du_killsL_372 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Arith.Machine.Chain.d_divides_214
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_178
         (coe d_imm'45'bound_80 (coe v0)) (coe v2)
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.litsOf
d_litsOf_378 ::
  T_TwoAddrArch_8 -> [AgdaAny] -> Integer -> Maybe Integer
d_litsOf_378 v0 v1 v2
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> case coe v2 of
             0 -> coe d_immOf_60 v0 v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_litsOf_378 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.codeOr
d_codeOr_392 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 -> [AgdaAny]
d_codeOr_392 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe d_chainCode_340 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_trapI_76 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.rsigop
d_rsigop_408 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
d_rsigop_408 v0 ~v1 ~v2 v3 v4 v5 = du_rsigop_408 v0 v3 v4 v5
du_rsigop_408 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
du_rsigop_408 v0 v1 v2 v3
  = coe
      d_codeOr_392 (coe v0) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_178
         (coe d_imm'45'bound_80 (coe v0))
         (coe d_litsOf_378 (coe v0) (coe v2))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.nthQ
d_nthQ_476 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
d_nthQ_476 v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12 v13
           v14
  = du_nthQ_476 v0 v2 v12 v13 v14
du_nthQ_476 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
du_nthQ_476 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
        -> coe v1 (d_spare_78 (coe v0))
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7 v8
        -> case coe v2 of
             (:) v9 v10
               -> case coe v4 of
                    0 -> coe v7
                    _ -> let v11 = subInt (coe v4) (coe (1 :: Integer)) in
                         coe
                           (coe du_nthQ_476 (coe v0) (coe v1) (coe v10) (coe v8) (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.opndQ
d_opndQ_494 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 -> AgdaAny
d_opndQ_494 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12 v13
            v14
  = du_opndQ_494 v0 v2 v3 v12 v13 v14
du_opndQ_494 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 -> AgdaAny
du_opndQ_494 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_24 v6
        -> coe du_nthQ_476 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_26 v6 -> coe v2 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.ifAll
d_ifAll_508 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  Bool ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ifAll_508 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
            ~v13 v14
  = du_ifAll_508 v12 v14
du_ifAll_508 ::
  Bool ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_ifAll_508 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      else coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v1
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.movReg-all
d_movReg'45'all_524 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  AgdaAny ->
  Maybe AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_movReg'45'all_524 v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                    v12 v13 v14 v15
  = du_movReg'45'all_524 v0 v2 v5 v12 v13 v14 v15
du_movReg'45'all_524 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  Maybe AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_movReg'45'all_524 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_ifAll_508 (coe d_eqR_52 v0 v7 v3)
             (coe v2 (coe d_regO_54 v0 v3) v5 (coe v1 v3) v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe v2 (coe d_regO_54 v0 v3) v5 (coe v1 v3) v6)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.opsCode-all
d_opsCode'45'all_546 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opsCode'45'all_546 v0 ~v1 v2 v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11 v12
                     v13 v14 v15
  = du_opsCode'45'all_546
      v0 v2 v3 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
du_opsCode'45'all_546 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opsCode'45'all_546 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v13 v14
        -> case coe v13 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
               -> case coe v15 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v3 (coe d_regO_54 v0 v11) (d_opnd_140 (coe v0) (coe v9) (coe v16))
                              (coe v1 v11)
                              (coe
                                 du_opndQ_494 (coe v0) (coe v1) (coe v2) (coe v9) (coe v10)
                                 (coe v16)))
                           (coe
                              du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                              (coe v14))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v4 (coe d_regO_54 v0 v11) (d_opnd_140 (coe v0) (coe v9) (coe v16))
                              (coe v1 v11)
                              (coe
                                 du_opndQ_494 (coe v0) (coe v1) (coe v2) (coe v9) (coe v10)
                                 (coe v16)))
                           (coe
                              du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                              (coe v14))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v5 v11 (d_opnd_140 (coe v0) (coe v9) (coe v16))
                              (coe
                                 du_opndQ_494 (coe v0) (coe v1) (coe v2) (coe v9) (coe v10)
                                 (coe v16)))
                           (coe
                              du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                              (coe v14))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cdiv_16
                      -> case coe v16 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_24 v17
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6
                                  (coe
                                     du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v11) (coe v14))
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_26 v17
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                                  (coe
                                     d_divI_72 v0 v11 v17
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                                  (coe v7 v11 v17 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                                  (coe
                                     du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v11) (coe v14))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_crem_18
                      -> case coe v16 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_24 v17
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6
                                  (coe
                                     du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v11) (coe v14))
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_26 v17
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                                  (coe
                                     d_divI_72 v0 v11 v17
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                                  (coe v7 v11 v17 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                                  (coe
                                     du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v11) (coe v14))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_ccmp_20 v17
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                           (coe d_cmpI_74 v0 v17 v11 (d_opnd_140 (coe v0) (coe v9) (coe v16)))
                           (coe
                              v8 v17 v11 (d_opnd_140 (coe v0) (coe v9) (coe v16))
                              (coe
                                 du_opndQ_494 (coe v0) (coe v1) (coe v2) (coe v9) (coe v10)
                                 (coe v16)))
                           (coe
                              du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                              (coe v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.chainSwapped-all
d_chainSwapped'45'all_624 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_chainSwapped'45'all_624 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11
                          v12 v13 v14 v15
  = du_chainSwapped'45'all_624
      v0 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
du_chainSwapped'45'all_624 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_chainSwapped'45'all_624 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
                           v12 v13
  = case coe v13 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_38 v14 v15
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
             (coe
                d_movReg_214 (coe v0)
                (coe du_t_640 (coe v0) (coe v10) (coe v12) (coe v14) (coe v15))
                (coe d_regOf_58 v0 (d_opnd_140 (coe v0) (coe v10) (coe v14)))
                (coe d_opnd_140 (coe v0) (coe v10) (coe v14)))
             (coe
                du_movReg'45'all_524 (coe v0) (coe v1) (coe v3)
                (coe du_t_640 (coe v0) (coe v10) (coe v12) (coe v14) (coe v15))
                (coe d_regOf_58 v0 (d_opnd_140 (coe v0) (coe v10) (coe v14)))
                (coe d_opnd_140 (coe v0) (coe v10) (coe v14))
                (coe
                   du_opndQ_494 (coe v0) (coe v1) (coe v2) (coe v10) (coe v11)
                   (coe v14)))
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                (coe
                   d_opsCode_232 (coe v0) (coe v10)
                   (coe du_t_640 (coe v0) (coe v10) (coe v12) (coe v14) (coe v15))
                   (coe v15))
                (coe
                   du_opsCode'45'all_546 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                   (coe du_t_640 (coe v0) (coe v10) (coe v12) (coe v14) (coe v15))
                   (coe v15))
                (coe
                   du_movReg'45'all_524 (coe v0) (coe v1) (coe v3) (coe v12)
                   (coe
                      d_regOf_58 v0
                      (coe
                         d_regO_54 v0
                         (coe du_t_640 (coe v0) (coe v10) (coe v12) (coe v14) (coe v15))))
                   (coe
                      d_regO_54 v0
                      (coe du_t_640 (coe v0) (coe v10) (coe v12) (coe v14) (coe v15)))
                   (coe
                      v1
                      (coe du_t_640 (coe v0) (coe v10) (coe v12) (coe v14) (coe v15)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only._.t
d_t_640 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
d_t_640 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12 ~v13
        v14 v15 v16
  = du_t_640 v0 v12 v14 v15 v16
du_t_640 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_22 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
du_t_640 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_readLate_320 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      (coe d_spare_78 (coe v0)) (coe v2)
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.codeOr-all
d_codeOr'45'all_648 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_codeOr'45'all_648 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15
  = du_codeOr'45'all_648
      v0 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
du_codeOr'45'all_648 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_28 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_codeOr'45'all_648 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v13 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
        -> coe
             du_chainSwapped'45'all_624 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
             (coe v11) (coe v12)
             (coe d_swap_190 (coe v0) (coe v10) (coe v12) (coe v14))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.rsigop-all
d_rsigop'45'all_672 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_rsigop'45'all_672 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 ~v12
                    ~v13 v14 v15 v16 v17
  = du_rsigop'45'all_672
      v0 v2 v3 v5 v6 v7 v8 v9 v10 v11 v14 v15 v16 v17
du_rsigop'45'all_672 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  (MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
   AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_rsigop'45'all_672 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = coe
      du_codeOr'45'all_648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v11) (coe v13)
      (coe v12)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_178
         (coe d_imm'45'bound_80 (coe v0))
         (coe d_litsOf_378 (coe v0) (coe v11))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v10)))
