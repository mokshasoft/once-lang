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
import qualified MAlonzo.Code.Once.Arith.Machine.Chain
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.Arith.Machine.TwoAddr.TwoAddrArch
d_TwoAddrArch_8 = ()
data T_TwoAddrArch_8
  = C_constructor_70 (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny) (Integer -> AgdaAny)
                     (AgdaAny -> Maybe AgdaAny) (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny -> AgdaAny) (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny) (AgdaAny -> AgdaAny -> AgdaAny)
                     AgdaAny AgdaAny Integer
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Reg
d_Reg_40 :: T_TwoAddrArch_8 -> ()
d_Reg_40 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Opnd
d_Opnd_42 :: T_TwoAddrArch_8 -> ()
d_Opnd_42 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Ins
d_Ins_44 :: T_TwoAddrArch_8 -> ()
d_Ins_44 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.eqR
d_eqR_46 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_46 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.regO
d_regO_48 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny
d_regO_48 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.immO
d_immO_50 :: T_TwoAddrArch_8 -> Integer -> AgdaAny
d_immO_50 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.regOf
d_regOf_52 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny
d_regOf_52 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.readsO
d_readsO_54 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_readsO_54 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.movI
d_movI_56 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_movI_56 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.addI
d_addI_58 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_addI_58 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.subI
d_subI_60 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_subI_60 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.mulI
d_mulI_62 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mulI_62 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.trapI
d_trapI_64 :: T_TwoAddrArch_8 -> AgdaAny
d_trapI_64 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.spare
d_spare_66 :: T_TwoAddrArch_8 -> AgdaAny
d_spare_66 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.imm-bound
d_imm'45'bound_68 :: T_TwoAddrArch_8 -> Integer
d_imm'45'bound_68 v0
  = case coe v0 of
      C_constructor_70 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
        -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Ins
d_Ins_78 :: T_TwoAddrArch_8 -> ()
d_Ins_78 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Opnd
d_Opnd_80 :: T_TwoAddrArch_8 -> ()
d_Opnd_80 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Reg
d_Reg_82 :: T_TwoAddrArch_8 -> ()
d_Reg_82 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.addI
d_addI_84 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_addI_84 v0 = coe d_addI_58 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.eqR
d_eqR_86 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_86 v0 = coe d_eqR_46 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.imm-bound
d_imm'45'bound_88 :: T_TwoAddrArch_8 -> Integer
d_imm'45'bound_88 v0 = coe d_imm'45'bound_68 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.immO
d_immO_90 :: T_TwoAddrArch_8 -> Integer -> AgdaAny
d_immO_90 v0 = coe d_immO_50 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.movI
d_movI_92 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_movI_92 v0 = coe d_movI_56 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.mulI
d_mulI_94 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mulI_94 v0 = coe d_mulI_62 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.readsO
d_readsO_96 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_readsO_96 v0 = coe d_readsO_54 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.regO
d_regO_98 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny
d_regO_98 v0 = coe d_regO_48 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.regOf
d_regOf_100 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny
d_regOf_100 v0 = coe d_regOf_52 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.spare
d_spare_102 :: T_TwoAddrArch_8 -> AgdaAny
d_spare_102 v0 = coe d_spare_66 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.subI
d_subI_104 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_subI_104 v0 = coe d_subI_60 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.trapI
d_trapI_106 :: T_TwoAddrArch_8 -> AgdaAny
d_trapI_106 v0 = coe d_trapI_64 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr.nth
d_nth_108 :: T_TwoAddrArch_8 -> [AgdaAny] -> Integer -> AgdaAny
d_nth_108 v0 v1 v2
  = case coe v1 of
      [] -> coe d_regO_48 v0 (d_spare_66 (coe v0))
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_nth_108 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.opnd
d_opnd_122 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 -> AgdaAny
d_opnd_122 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v3
        -> coe d_nth_108 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v3
        -> coe d_immO_50 v0 v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readsL
d_readsL_132 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 -> Bool
d_readsL_132 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v4
        -> coe d_readsO_54 v0 (d_nth_108 (coe v0) (coe v1) (coe v4)) v2
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readsR
d_readsR_146 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_146 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe d_readsL_132 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe d_readsR_146 (coe v0) (coe v1) (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.swap1
d_swap1_160 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22
d_swap1_160 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe d_readsL_132 (coe v0) (coe v1) (coe v2) (coe v5))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe d_readsL_132 (coe v0) (coe v1) (coe v2) (coe v4))))
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 (coe v5)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 (coe v4)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v5))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.swap
d_swap_172 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22
d_swap_172 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 v4 v5
        -> case coe v5 of
             (:) v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> case coe v8 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                             -> case coe v7 of
                                  []
                                    -> coe
                                         d_swap1_160 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                                         (coe v9)
                                  _ -> coe v3
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                             -> case coe v7 of
                                  []
                                    -> coe
                                         d_swap1_160 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                                         (coe v9)
                                  _ -> coe v3
                           _ -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.movReg
d_movReg_196 ::
  T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny -> AgdaAny -> [AgdaAny]
d_movReg_196 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_eqR_46 v0 v4 v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_movI_56 v0 (coe d_regO_48 v0 v1) v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_movI_56 v0 (coe d_regO_48 v0 v1) v3)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.movIn
d_movIn_208 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> [AgdaAny]
d_movIn_208 v0 v1 v2
  = coe
      d_movReg_196 (coe v0) (coe v1) (coe d_regOf_52 v0 v2) (coe v2)
-- Once.Arith.Machine.TwoAddr.TwoAddr.opsCode
d_opsCode_214 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_opsCode_214 v0 v1 v2 v3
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
                              d_addI_58 v0 (coe d_regO_48 v0 v2)
                              (d_opnd_122 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_214 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              d_subI_60 v0 (coe d_regO_48 v0 v2)
                              (d_opnd_122 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_214 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_mulI_62 v0 v2 (d_opnd_122 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_214 (coe v0) (coe v1) (coe v2) (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainInto
d_chainInto_244 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> [AgdaAny]
d_chainInto_244 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                d_movIn_208 (coe v0) (coe v3)
                (coe d_opnd_122 (coe v0) (coe v1) (coe v5)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_opsCode_214 (coe v0) (coe v1) (coe v3) (coe v6))
                (coe d_movIn_208 (coe v0) (coe v2) (coe d_regO_48 v0 v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainSwapped
d_chainSwapped_256 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> [AgdaAny]
d_chainSwapped_256 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 v4 v5
        -> coe
             d_chainInto_244 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_readsR_146 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe d_spare_66 (coe v0)) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainCode
d_chainCode_266 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> [AgdaAny]
d_chainCode_266 v0 v1 v2 v3
  = coe
      d_chainSwapped_256 (coe v0) (coe v1) (coe v2)
      (coe d_swap_172 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.Arith.Machine.TwoAddr.TwoAddr.isChain
d_isChain_274 ::
  T_TwoAddrArch_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> Bool
d_isChain_274 ~v0 v1 = du_isChain_274 v1
du_isChain_274 ::
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> Bool
du_isChain_274 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.inline?
d_inline'63'_280 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline'63'_280 v0 ~v1 ~v2 v3 = du_inline'63'_280 v0 v3
du_inline'63'_280 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inline'63'_280 v0 v1
  = coe
      du_isChain_274
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_94
         (coe d_imm'45'bound_68 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.codeOr
d_codeOr_284 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> [AgdaAny]
d_codeOr_284 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe d_chainCode_266 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_trapI_64 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.rsigop
d_rsigop_300 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
d_rsigop_300 v0 ~v1 ~v2 v3 v4 v5 = du_rsigop_300 v0 v3 v4 v5
du_rsigop_300 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
du_rsigop_300 v0 v1 v2 v3
  = coe
      d_codeOr_284 (coe v0) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_94
         (coe d_imm'45'bound_68 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.nthQ
d_nthQ_352 ::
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
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
d_nthQ_352 v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_nthQ_352 v0 v2 v10 v11 v12
du_nthQ_352 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
du_nthQ_352 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
        -> coe v1 (d_spare_66 (coe v0))
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7 v8
        -> case coe v2 of
             (:) v9 v10
               -> case coe v4 of
                    0 -> coe v7
                    _ -> let v11 = subInt (coe v4) (coe (1 :: Integer)) in
                         coe
                           (coe du_nthQ_352 (coe v0) (coe v1) (coe v10) (coe v8) (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.opndQ
d_opndQ_370 ::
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
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 -> AgdaAny
d_opndQ_370 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_opndQ_370 v0 v2 v3 v10 v11 v12
du_opndQ_370 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 -> AgdaAny
du_opndQ_370 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v6
        -> coe du_nthQ_352 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v6 -> coe v2 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.ifAll
d_ifAll_384 ::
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
  Bool ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ifAll_384 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 v12
  = du_ifAll_384 v10 v12
du_ifAll_384 ::
  Bool ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_ifAll_384 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      else coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v1
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.movReg-all
d_movReg'45'all_400 ::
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
  AgdaAny ->
  Maybe AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_movReg'45'all_400 v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 v10 v11
                    v12 v13
  = du_movReg'45'all_400 v0 v2 v5 v10 v11 v12 v13
du_movReg'45'all_400 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  Maybe AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_movReg'45'all_400 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_ifAll_384 (coe d_eqR_46 v0 v7 v3)
             (coe v2 (coe d_regO_48 v0 v3) v5 (coe v1 v3) v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe v2 (coe d_regO_48 v0 v3) v5 (coe v1 v3) v6)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.opsCode-all
d_opsCode'45'all_422 ::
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
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opsCode'45'all_422 v0 ~v1 v2 v3 ~v4 ~v5 v6 v7 v8 ~v9 v10 v11 v12
                     v13
  = du_opsCode'45'all_422 v0 v2 v3 v6 v7 v8 v10 v11 v12 v13
du_opsCode'45'all_422 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opsCode'45'all_422 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v10 v11
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
               -> case coe v12 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v3 (coe d_regO_48 v0 v8) (d_opnd_122 (coe v0) (coe v6) (coe v13))
                              (coe v1 v8)
                              (coe
                                 du_opndQ_370 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
                                 (coe v13)))
                           (coe
                              du_opsCode'45'all_422 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v11))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v4 (coe d_regO_48 v0 v8) (d_opnd_122 (coe v0) (coe v6) (coe v13))
                              (coe v1 v8)
                              (coe
                                 du_opndQ_370 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
                                 (coe v13)))
                           (coe
                              du_opsCode'45'all_422 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v11))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v5 v8 (d_opnd_122 (coe v0) (coe v6) (coe v13))
                              (coe
                                 du_opndQ_370 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
                                 (coe v13)))
                           (coe
                              du_opsCode'45'all_422 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.chainSwapped-all
d_chainSwapped'45'all_458 ::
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
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_chainSwapped'45'all_458 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 ~v9 v10 v11
                          v12 v13
  = du_chainSwapped'45'all_458 v0 v2 v3 v5 v6 v7 v8 v10 v11 v12 v13
du_chainSwapped'45'all_458 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_chainSwapped'45'all_458 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
             (coe
                d_movReg_196 (coe v0)
                (coe du_t_474 (coe v0) (coe v7) (coe v9) (coe v12))
                (coe d_regOf_52 v0 (d_opnd_122 (coe v0) (coe v7) (coe v11)))
                (coe d_opnd_122 (coe v0) (coe v7) (coe v11)))
             (coe
                du_movReg'45'all_400 (coe v0) (coe v1) (coe v3)
                (coe du_t_474 (coe v0) (coe v7) (coe v9) (coe v12))
                (coe d_regOf_52 v0 (d_opnd_122 (coe v0) (coe v7) (coe v11)))
                (coe d_opnd_122 (coe v0) (coe v7) (coe v11))
                (coe
                   du_opndQ_370 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)
                   (coe v11)))
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                (coe
                   d_opsCode_214 (coe v0) (coe v7)
                   (coe du_t_474 (coe v0) (coe v7) (coe v9) (coe v12)) (coe v12))
                (coe
                   du_opsCode'45'all_422 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8)
                   (coe du_t_474 (coe v0) (coe v7) (coe v9) (coe v12)) (coe v12))
                (coe
                   du_movReg'45'all_400 (coe v0) (coe v1) (coe v3) (coe v9)
                   (coe
                      d_regOf_52 v0
                      (coe
                         d_regO_48 v0 (coe du_t_474 (coe v0) (coe v7) (coe v9) (coe v12))))
                   (coe
                      d_regO_48 v0 (coe du_t_474 (coe v0) (coe v7) (coe v9) (coe v12)))
                   (coe v1 (coe du_t_474 (coe v0) (coe v7) (coe v9) (coe v12)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only._.t
d_t_474 ::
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
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
d_t_474 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 v12 ~v13
        v14
  = du_t_474 v0 v10 v12 v14
du_t_474 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
du_t_474 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_readsR_146 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe d_spare_66 (coe v0)) (coe v2)
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.codeOr-all
d_codeOr'45'all_482 ::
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
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_codeOr'45'all_482 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_codeOr'45'all_482 v0 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_codeOr'45'all_482 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_codeOr'45'all_482 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v12
        -> coe
             du_chainSwapped'45'all_458 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5) (coe v6) (coe v8) (coe v9) (coe v10)
             (coe d_swap_172 (coe v0) (coe v8) (coe v10) (coe v12))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.rsigop-all
d_rsigop'45'all_506 ::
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
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_rsigop'45'all_506 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 v9 ~v10 ~v11 v12
                    v13 v14 v15
  = du_rsigop'45'all_506 v0 v2 v3 v5 v6 v7 v8 v9 v12 v13 v14 v15
du_rsigop'45'all_506 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_rsigop'45'all_506 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      du_codeOr'45'all_482 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v9) (coe v11) (coe v10)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_94
         (coe d_imm'45'bound_68 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v8)))
