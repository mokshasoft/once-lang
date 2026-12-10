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

module MAlonzo.Code.Once.Arith.Machine.Chain where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.Arith.Machine.Chain.COp
d_COp_8 = ()
data T_COp_8 = C_cadd_10 | C_csub_12 | C_cmul_14
-- Once.Arith.Machine.Chain.Leaf
d_Leaf_16 = ()
data T_Leaf_16 = C_lword_18 Integer | C_limm_20 Integer
-- Once.Arith.Machine.Chain.Chain
d_Chain_22 = ()
data T_Chain_22
  = C_chain_32 T_Leaf_16 [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.Arith.Machine.Chain.Chain.first
d_first_28 :: T_Chain_22 -> T_Leaf_16
d_first_28 v0
  = case coe v0 of
      C_chain_32 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.Chain.rest
d_rest_30 :: T_Chain_22 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_rest_30 v0
  = case coe v0 of
      C_chain_32 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.leafOf
d_leafOf_36 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  Integer ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 -> Maybe T_Leaf_16
d_leafOf_36 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.Arith.Machine.IR.C_alit_14 v4
           -> case coe v4 of
                _ | coe geqInt (coe v4) (coe (0 :: Integer)) ->
                    coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe ltInt (coe v4) (coe v1))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_limm_20 (coe v4)))
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v3
         MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v5
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   C_lword_18
                   (coe
                      MAlonzo.Code.Once.Arith.Machine.Shape.du_flat'45'off_178 (coe v0)
                      (coe v5)))
         _ -> coe v3)
-- Once.Arith.Machine.Chain.snoc
d_snoc_48 ::
  T_COp_8 -> Maybe T_Chain_22 -> Maybe T_Leaf_16 -> Maybe T_Chain_22
d_snoc_48 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
           -> case coe v4 of
                C_chain_32 v5 v6
                  -> case coe v2 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 C_chain_32 (coe v5)
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                                          (coe v7))
                                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v3)
-- Once.Arith.Machine.Chain.leafChain
d_leafChain_60 :: Maybe T_Leaf_16 -> Maybe T_Chain_22
d_leafChain_60 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                C_chain_32 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.chainOf
d_chainOf_66 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  Integer ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  Maybe T_Chain_22
d_chainOf_66 v0 v1 v2
  = let v3
          = d_leafChain_60 (coe d_leafOf_36 (coe v0) (coe v1) (coe v2)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v5 v6
           -> coe
                d_snoc_48 (coe C_cadd_10)
                (coe d_chainOf_66 (coe v0) (coe v1) (coe v5))
                (coe d_leafOf_36 (coe v0) (coe v1) (coe v6))
         MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28 v5 v6
           -> coe
                d_snoc_48 (coe C_csub_12)
                (coe d_chainOf_66 (coe v0) (coe v1) (coe v5))
                (coe d_leafOf_36 (coe v0) (coe v1) (coe v6))
         MAlonzo.Code.Once.Arith.Machine.IR.C_amul_32 v5 v6
           -> coe
                d_snoc_48 (coe C_cmul_14)
                (coe d_chainOf_66 (coe v0) (coe v1) (coe v5))
                (coe d_leafOf_36 (coe v0) (coe v1) (coe v6))
         _ -> coe v3)
-- Once.Arith.Machine.Chain.chainSem
d_chainSem_94 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Integer ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_22
d_chainSem_94 ~v0 ~v1 v2 v3 = du_chainSem_94 v2 v3
du_chainSem_94 ::
  Integer ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_22
du_chainSem_94 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v3 v4 v5
           -> case coe v4 of
                MAlonzo.Code.Once.Arith.Type.C_NInt_8
                  -> coe d_chainOf_66 (coe v3) (coe v0) (coe v5)
                _ -> coe v2
         _ -> coe v2)
