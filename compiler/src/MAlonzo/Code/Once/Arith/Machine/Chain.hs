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
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.Arith.Machine.Chain.COp
d_COp_8 = ()
data T_COp_8
  = C_cadd_10 | C_csub_12 | C_cmul_14 | C_cdiv_16 | C_crem_18 |
    C_ccmp_20 MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
-- Once.Arith.Machine.Chain.Leaf
d_Leaf_22 = ()
data T_Leaf_22 = C_lword_24 Integer | C_limm_26 Integer
-- Once.Arith.Machine.Chain.Chain
d_Chain_28 = ()
data T_Chain_28
  = C_chain_38 T_Leaf_22 [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.Arith.Machine.Chain.Chain.first
d_first_34 :: T_Chain_28 -> T_Leaf_22
d_first_34 v0
  = case coe v0 of
      C_chain_38 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.Chain.rest
d_rest_36 :: T_Chain_28 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_rest_36 v0
  = case coe v0 of
      C_chain_38 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.leafOf
d_leafOf_42 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  Integer ->
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 -> Maybe T_Leaf_22
d_leafOf_42 v0 v1 v2 v3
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
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_limm_26 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v4
         MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v6
           -> coe
                d_leafIn_44 (coe v1)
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
d_leafIn_44 ::
  Integer -> Integer -> Maybe Integer -> Maybe T_Leaf_22
d_leafIn_44 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe ltInt (coe v3) (coe v0))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_limm_26 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_lword_24 (coe v1)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_lword_24 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.snoc
d_snoc_72 ::
  T_COp_8 -> Maybe T_Chain_28 -> Maybe T_Leaf_22 -> Maybe T_Chain_28
d_snoc_72 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
           -> case coe v4 of
                C_chain_38 v5 v6
                  -> case coe v2 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 C_chain_38 (coe v5)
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
d_safeLf_84 :: T_Leaf_22 -> Bool
d_safeLf_84 v0
  = case coe v0 of
      C_lword_24 v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_limm_26 v1
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.safeL
d_safeL_86 :: [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_safeL_86 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v3 of
                    C_cadd_10 -> coe d_safeL_86 (coe v2)
                    C_csub_12 -> coe d_safeL_86 (coe v2)
                    C_cmul_14 -> coe d_safeL_86 (coe v2)
                    C_cdiv_16
                      -> coe
                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                           (coe d_safeLf_84 (coe v4)) (coe d_safeL_86 (coe v2))
                    C_crem_18
                      -> coe
                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                           (coe d_safeLf_84 (coe v4)) (coe d_safeL_86 (coe v2))
                    C_ccmp_20 v5 -> coe d_safeL_86 (coe v2)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.safeDiv
d_safeDiv_104 :: Maybe T_Chain_28 -> Bool
d_safeDiv_104 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_chain_38 v2 v3 -> coe d_safeL_86 (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.leafChain
d_leafChain_110 :: Maybe T_Leaf_22 -> Maybe T_Chain_28
d_leafChain_110 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                C_chain_38 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.chainOf
d_chainOf_116 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  Integer ->
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  Maybe T_Chain_28
d_chainOf_116 v0 v1 v2 v3
  = let v4
          = d_leafChain_110
              (coe d_leafOf_42 (coe v0) (coe v1) (coe v2) (coe v3)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v6 v7
           -> coe
                d_snoc_72 (coe C_cadd_10)
                (coe d_chainOf_116 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_42 (coe v0) (coe v1) (coe v2) (coe v7))
         MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28 v6 v7
           -> coe
                d_snoc_72 (coe C_csub_12)
                (coe d_chainOf_116 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_42 (coe v0) (coe v1) (coe v2) (coe v7))
         MAlonzo.Code.Once.Arith.Machine.IR.C_amul_32 v6 v7
           -> coe
                d_snoc_72 (coe C_cmul_14)
                (coe d_chainOf_116 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_42 (coe v0) (coe v1) (coe v2) (coe v7))
         MAlonzo.Code.Once.Arith.Machine.IR.C_adiv_36 v6 v7
           -> coe
                d_snoc_72 (coe C_cdiv_16)
                (coe d_chainOf_116 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_42 (coe v0) (coe v1) (coe v2) (coe v7))
         MAlonzo.Code.Once.Arith.Machine.IR.C_amod_38 v5 v6
           -> coe
                d_snoc_72 (coe C_crem_18)
                (coe d_chainOf_116 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe d_leafOf_42 (coe v0) (coe v1) (coe v2) (coe v6))
         MAlonzo.Code.Once.Arith.Machine.IR.C_acmp_46 v5 v6 v7
           -> coe
                d_snoc_72 (coe C_ccmp_20 (coe v5))
                (coe d_chainOf_116 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe d_leafOf_42 (coe v0) (coe v1) (coe v2) (coe v7))
         _ -> coe v4)
-- Once.Arith.Machine.Chain.chainSemL
d_chainSemL_178 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Integer ->
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_28
d_chainSemL_178 ~v0 ~v1 v2 v3 v4 = du_chainSemL_178 v2 v3 v4
du_chainSemL_178 ::
  Integer ->
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_28
du_chainSemL_178 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Arith.Type.C_NInt_8
                  -> coe d_chainOf_116 (coe v4) (coe v0) (coe v1) (coe v6)
                _ -> coe v3
         _ -> coe v3)
-- Once.Arith.Machine.Chain.chainSem
d_chainSem_194 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Integer ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_28
d_chainSem_194 ~v0 ~v1 v2 = du_chainSem_194 v2
du_chainSem_194 ::
  Integer ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Maybe T_Chain_28
du_chainSem_194 v0
  = coe
      du_chainSemL_178 (coe v0)
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
-- Once.Arith.Machine.Chain.divL
d_divL_200 :: [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_divL_200 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v3 of
                    C_cadd_10 -> coe d_divL_200 (coe v2)
                    C_csub_12 -> coe d_divL_200 (coe v2)
                    C_cmul_14 -> coe d_divL_200 (coe v2)
                    C_cdiv_16 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                    C_crem_18 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                    C_ccmp_20 v5 -> coe d_divL_200 (coe v2)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.Chain.divides
d_divides_214 :: Maybe T_Chain_28 -> Bool
d_divides_214 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_chain_38 v2 v3 -> coe d_divL_200 (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
