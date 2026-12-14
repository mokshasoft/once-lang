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
import qualified MAlonzo.Code.Agda.Builtin.Bool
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
data T_COp_8
  = C_cadd_10 | C_csub_12 | C_cmul_14 | C_cdiv_16 | C_crem_18
-- Once.Arith.Machine.Chain.Leaf
d_Leaf_20 = ()
data T_Leaf_20 = C_lword_22 Integer | C_limm_24 Integer
-- Once.Arith.Machine.Chain.Chain
d_Chain_26 = ()
data T_Chain_26
  = C_chain_36 T_Leaf_20 [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.Arith.Machine.Chain.Chain.first
d_first_32 :: T_Chain_26 -> T_Leaf_20
d_first_32 v0
  = case coe v0 of
      C_chain_36 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.Chain.rest
d_rest_34 :: T_Chain_26 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_rest_34 v0
  = case coe v0 of
      C_chain_36 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.leafOf
d_leafOf_40 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  Integer ->
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 -> Maybe T_Leaf_20
d_leafOf_40 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.Arith.Machine.IR.C_alit_14 v5
           -> case coe v5 of
                _ | coe geqInt (coe v5) (coe (0 :: Integer)) ->
                    coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe ltInt (coe v5) (coe v1))
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_limm_24 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v4
         MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v6
           -> coe
                d_leafIn_42 (coe v1)
                (coe
                   MAlonzo.Code.Once.Arith.Machine.Shape.du_flat'45'off_178 (coe v0)
                   (coe v6))
                (coe
                   v2
                   (coe
                      MAlonzo.Code.Once.Arith.Machine.Shape.du_flat'45'off_178 (coe v0)
                      (coe v6)))
         _ -> coe v4)
-- Once.Arith.Machine.Chain.leafIn
d_leafIn_42 ::
  Integer -> Integer -> Maybe Integer -> Maybe T_Leaf_20
d_leafIn_42 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe ltInt (coe v3) (coe v0))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_limm_24 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_lword_22 (coe v1)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_lword_22 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.snoc
d_snoc_70 ::
  T_COp_8 -> Maybe T_Chain_26 -> Maybe T_Leaf_20 -> Maybe T_Chain_26
d_snoc_70 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
           -> case coe v4 of
                C_chain_36 v5 v6
                  -> case coe v2 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 C_chain_36 (coe v5)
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
-- Once.Arith.Machine.Chain.safeLf
d_safeLf_82 :: T_Leaf_20 -> Bool
d_safeLf_82 v0
  = case coe v0 of
      C_lword_22 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_limm_24 v1
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.safeL
d_safeL_84 :: [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_safeL_84 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v3 of
                    C_cadd_10 -> coe d_safeL_84 (coe v2)
                    C_csub_12 -> coe d_safeL_84 (coe v2)
                    C_cmul_14 -> coe d_safeL_84 (coe v2)
                    C_cdiv_16
                      -> coe
                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                           (coe d_safeLf_82 (coe v4)) (coe d_safeL_84 (coe v2))
                    C_crem_18
                      -> coe
                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                           (coe d_safeLf_82 (coe v4)) (coe d_safeL_84 (coe v2))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.safeDiv
d_safeDiv_100 :: Maybe T_Chain_26 -> Bool
d_safeDiv_100 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_chain_36 v2 v3 -> coe d_safeL_84 (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.leafChain
d_leafChain_106 :: Maybe T_Leaf_20 -> Maybe T_Chain_26
d_leafChain_106 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                C_chain_36 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.chainOf
d_chainOf_112 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  Integer ->
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  Maybe T_Chain_26
d_chainOf_112 v0 v1 v2 v3
  = let v4
          = d_leafChain_106
              (coe d_leafOf_40 (coe v0) (coe v1) (coe v2) (coe v3)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v6 v7
           -> coe
                d_snoc_70 (coe C_cadd_10)
                (coe d_chainOf_112 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_40 (coe v0) (coe v1) (coe v2) (coe v7))
         MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28 v6 v7
           -> coe
                d_snoc_70 (coe C_csub_12)
                (coe d_chainOf_112 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_40 (coe v0) (coe v1) (coe v2) (coe v7))
         MAlonzo.Code.Once.Arith.Machine.IR.C_amul_32 v6 v7
           -> coe
                d_snoc_70 (coe C_cmul_14)
                (coe d_chainOf_112 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_40 (coe v0) (coe v1) (coe v2) (coe v7))
         MAlonzo.Code.Once.Arith.Machine.IR.C_adiv_36 v6 v7
           -> coe
                d_snoc_70 (coe C_cdiv_16)
                (coe d_chainOf_112 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_40 (coe v0) (coe v1) (coe v2) (coe v7))
         MAlonzo.Code.Once.Arith.Machine.IR.C_amod_38 v5 v6
           -> coe
                d_snoc_70 (coe C_crem_18)
                (coe d_chainOf_112 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe d_leafOf_40 (coe v0) (coe v1) (coe v2) (coe v6))
         _ -> coe v4)
-- Once.Arith.Machine.Chain.chainSemL
d_chainSemL_164 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Integer ->
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_26
d_chainSemL_164 ~v0 ~v1 v2 v3 v4 = du_chainSemL_164 v2 v3 v4
du_chainSemL_164 ::
  Integer ->
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_26
du_chainSemL_164 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Arith.Type.C_NInt_8
                  -> coe d_chainOf_112 (coe v4) (coe v0) (coe v1) (coe v6)
                _ -> coe v3
         _ -> coe v3)
-- Once.Arith.Machine.Chain.chainSem
d_chainSem_180 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Integer ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_26
d_chainSem_180 ~v0 ~v1 v2 = du_chainSem_180 v2
du_chainSem_180 ::
  Integer ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_26
du_chainSem_180 v0
  = coe
      du_chainSemL_164 (coe v0)
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
