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

module MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.Base
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Membership.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd

-- Once.CCC.Codegen.AllocExpandClasses.size-of
d_size'45'of_8 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  [Integer]
d_size'45'of_8 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3704 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3710 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3714 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3716 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_860 v3 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_862 v3 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_864 v3 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_866 v3 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.AllocExpandClasses.sizes
d_sizes_24 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  [Integer]
d_sizes_24 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_size'45'of_8 (coe v1)) (coe d_sizes_24 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.Sz
d_Sz_30 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> ()
d_Sz_30 = erased
-- Once.CCC.Codegen.AllocExpandClasses.Fetch._.fetch
d_fetch_42 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688
d_fetch_42 ~v0 = du_fetch_42
du_fetch_42 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688
du_fetch_42 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.AllocExpandClasses.Fetch.sz-at
d_sz'45'at_52 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_sz'45'at_52 ~v0 v1 v2 ~v3 ~v4 ~v5 = du_sz'45'at_52 v1 v2
du_sz'45'at_52 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_sz'45'at_52 v0 v1
  = case coe v0 of
      (:) v2 v3
        -> case coe v1 of
             0 -> coe
                    (\ v4 ->
                       coe
                         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''737'_194
                         (d_size'45'of_8 (coe v2))
                         (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased))
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe
                    (coe
                       (\ v5 ->
                          coe
                            MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''691'_200
                            (d_size'45'of_8 (coe v2)) (d_sizes_24 (coe v3))
                            (coe du_sz'45'at_52 v3 v4 erased)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.Fetch.sz-alloc
d_sz'45'alloc_94 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_sz'45'alloc_94 ~v0 v1 v2 ~v3 ~v4 ~v5 = du_sz'45'alloc_94 v1 v2
du_sz'45'alloc_94 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_sz'45'alloc_94 v0 v1 = coe du_sz'45'at_52 v0 v1 erased
-- Once.CCC.Codegen.AllocExpandClasses.Fetch.sz-free
d_sz'45'free_112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_sz'45'free_112 ~v0 v1 v2 ~v3 ~v4 = du_sz'45'free_112 v1 v2
du_sz'45'free_112 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_sz'45'free_112 v0 v1 = coe du_sz'45'at_52 v0 v1 erased
-- Once.CCC.Codegen.AllocExpandClasses.Fetch.sz-chain
d_sz'45'chain_128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_sz'45'chain_128 ~v0 v1 v2 ~v3 ~v4 = du_sz'45'chain_128 v1 v2
du_sz'45'chain_128 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_sz'45'chain_128 v0 v1 = coe du_sz'45'at_52 v0 v1 erased
-- Once.CCC.Codegen.AllocExpandClasses.largest
d_largest_138 :: [Integer] -> Integer
d_largest_138
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpandClasses.≤-largest
d_'8804''45'largest_144 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_'8804''45'largest_144 ~v0 v1 v2 = du_'8804''45'largest_144 v1 v2
du_'8804''45'largest_144 ::
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_'8804''45'largest_144 v0 v1
  = case coe v0 of
      (:) v2 v3
        -> case coe v1 of
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v6
               -> coe
                    MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
                    (coe
                       MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                       (coe
                          MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                    (coe
                       MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                       (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                    (coe v2) (coe d_largest_138 v3)
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v6
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                    (coe du_'8804''45'largest_144 (coe v3) (coe v6))
                    (coe
                       MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                       (coe
                          MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                          (coe
                             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                       (coe
                          MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                          (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                       (coe v2) (coe d_largest_138 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.pool
d_pool_156 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8
d_pool_156 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.C_constructor_22
      (coe (1 :: Integer)) (coe (\ v1 -> 0 :: Integer))
      (coe
         (\ v1 ->
            MAlonzo.Code.Data.Nat.Base.d__'8852'__208
              (coe v1) (coe d_largest_138 (d_sizes_24 (coe v0)))))
-- Once.CCC.Codegen.AllocExpandClasses.Pool.C
d_C_168 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8
d_C_168 v0 = coe d_pool_156 (coe v0)
-- Once.CCC.Codegen.AllocExpandClasses.Pool.small
d_small_170 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_small_170 ~v0 = du_small_170
du_small_170 :: MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_small_170
  = coe
      MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
      (coe
         MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
         (coe
            MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
            (coe
               MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
               (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))))
-- Once.CCC.Codegen.AllocExpandClasses.Pool.in-range
d_in'45'range_174 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_in'45'range_174 ~v0 ~v1 = du_in'45'range_174
du_in'45'range_174 :: MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_in'45'range_174
  = coe
      MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
      (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
-- Once.CCC.Codegen.AllocExpandClasses.Pool.fits
d_fits_178 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fits_178 v0 v1
  = coe
      MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
      (coe
         MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
         (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
      (coe v1) (coe d_largest_138 (d_sizes_24 (coe v0)))
-- Once.CCC.Codegen.AllocExpandClasses.Pool.uniform
d_uniform_186 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_uniform_186 = erased
-- Once.CCC.Codegen.AllocExpandClasses.idx-of
d_idx'45'of_196 :: Integer -> [Integer] -> Integer
d_idx'45'of_196 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2)) (coe (0 :: Integer))
             (coe
                addInt (coe (1 :: Integer))
                (coe d_idx'45'of_196 (coe v0) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.idx-≤
d_idx'45''8804'_210 ::
  Integer -> [Integer] -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_idx'45''8804'_210 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      (:) v2 v3
        -> coe du_by_226 (coe v0) (coe v3) (coe eqInt (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses._.by
d_by_226 ::
  Integer ->
  Integer ->
  [Integer] -> Bool -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_by_226 v0 ~v1 v2 v3 = du_by_226 v0 v2 v3
du_by_226 ::
  Integer ->
  [Integer] -> Bool -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_by_226 v0 v1 v2
  = if coe v2
      then coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      else coe
             MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
             (d_idx'45''8804'_210 (coe v0) (coe v1))
-- Once.CCC.Codegen.AllocExpandClasses.idx-inj
d_idx'45'inj_234 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_idx'45'inj_234 = erased
-- Once.CCC.Codegen.AllocExpandClasses._.by
d_by_258 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_by_258 = erased
-- Once.CCC.Codegen.AllocExpandClasses._._.tl
d_tl_280 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tl_280 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
         ~v13 v14
  = du_tl_280 v14
du_tl_280 ::
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_tl_280 v0
  = case coe v0 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v3
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses._._._.no
d_no_292 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no_292 = erased
-- Once.CCC.Codegen.AllocExpandClasses.dsizes
d_dsizes_298 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  [Integer]
d_dsizes_298 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_deduplicate_882
      (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
      (coe d_sizes_24 (coe v0))
-- Once.CCC.Codegen.AllocExpandClasses.slab-of
d_slab'45'of_302 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Bool -> MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8
d_slab'45'of_302 v0 v1
  = if coe v1
      then coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpand.C_constructor_22
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.List.Base.du_length_268 (d_dsizes_298 (coe v0))))
             (coe
                (\ v2 -> d_idx'45'of_196 (coe v2) (coe d_dsizes_298 (coe v0))))
             (coe (\ v2 -> v2))
      else coe d_pool_156 (coe v0)
-- Once.CCC.Codegen.AllocExpandClasses.fits-slab
d_fits'45'slab_312 :: Integer -> Bool
d_fits'45'slab_312 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0)
      (coe (60 :: Integer))
-- Once.CCC.Codegen.AllocExpandClasses.slab
d_slab_316 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8
d_slab_316 v0
  = coe
      d_slab'45'of_302 (coe v0)
      (coe
         d_fits'45'slab_312
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268 (d_dsizes_298 (coe v0))))
-- Once.CCC.Codegen.AllocExpandClasses.Slab.∈-dd
d_'8712''45'dd_328 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_'8712''45'dd_328 ~v0 v1 v2 = du_'8712''45'dd_328 v1 v2
du_'8712''45'dd_328 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_'8712''45'dd_328 v0 v1
  = coe
      MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45'deduplicate'8314'_614
      (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796) (coe v0)
      (coe v1)
-- Once.CCC.Codegen.AllocExpandClasses.Slab.b
d_b_330 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] -> Bool
d_b_330 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268 (d_dsizes_298 (coe v0)))
      (coe (60 :: Integer))
-- Once.CCC.Codegen.AllocExpandClasses.Slab.C
d_C_332 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8
d_C_332 v0 = coe d_slab_316 (coe v0)
-- Once.CCC.Codegen.AllocExpandClasses.Slab.Asks
d_Asks_336 a0 a1 = ()
data T_Asks_336
  = C_constructor_372 MAlonzo.Code.Data.Nat.Base.T__'8804'__22
                      (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                      (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
-- Once.CCC.Codegen.AllocExpandClasses.Slab.Asks.small
d_small_356 ::
  T_Asks_336 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_small_356 v0
  = case coe v0 of
      C_constructor_372 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.Slab.Asks.in-range
d_in'45'range_360 ::
  T_Asks_336 -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_in'45'range_360 v0
  = case coe v0 of
      C_constructor_372 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.Slab.Asks.fits
d_fits_364 ::
  T_Asks_336 -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fits_364 v0
  = case coe v0 of
      C_constructor_372 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.Slab.Asks.uniform
d_uniform_370 ::
  T_Asks_336 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_uniform_370 = erased
-- Once.CCC.Codegen.AllocExpandClasses.Slab.asks
d_asks_376 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Asks_336
d_asks_376 v0 v1
  = if coe v1
      then coe
             (\ v2 ->
                coe
                  C_constructor_372
                  (coe
                     MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                     (coe
                        MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                        (coe
                           MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                           (coe
                              MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                              (coe
                                 MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                                 (coe
                                    MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                                    (coe
                                       MAlonzo.Code.Data.List.Base.du_foldr_216
                                       (let v3 = \ v3 -> addInt (coe (1 :: Integer)) (coe v3) in
                                        coe (coe (\ v4 -> v3)))
                                       (coe (0 :: Integer))
                                       (coe
                                          MAlonzo.Code.Data.List.Base.du_deduplicate_882
                                          (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
                                          (coe d_sizes_24 (coe v0))))))
                              (coe
                                 MAlonzo.Code.Data.Nat.Properties.du_'8804''45'reflexive_2896
                                 (coe (61 :: Integer)))))))
                  (\ v3 ->
                     coe
                       MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                       (d_idx'45''8804'_210 (coe v3) (coe d_dsizes_298 (coe v0))))
                  (\ v3 ->
                     MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v3)))
      else coe
             (\ v2 ->
                coe
                  C_constructor_372 (coe du_small_170)
                  (\ v3 -> coe du_in'45'range_174) (d_fits_178 (coe v0)))
-- Once.CCC.Codegen.AllocExpandClasses.Slab.A
d_A_394 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  T_Asks_336
d_A_394 v0 = coe d_asks_376 v0 (d_b_330 (coe v0)) erased
-- Once.CCC.Codegen.AllocExpandClasses.Slab.small
d_small_396 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_small_396 v0 = coe d_small_356 (coe d_A_394 (coe v0))
-- Once.CCC.Codegen.AllocExpandClasses.Slab.in-range
d_in'45'range_400 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_in'45'range_400 v0 = coe d_in'45'range_360 (coe d_A_394 (coe v0))
-- Once.CCC.Codegen.AllocExpandClasses.Slab.fits
d_fits_404 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fits_404 v0 = coe d_fits_364 (coe d_A_394 (coe v0))
-- Once.CCC.Codegen.AllocExpandClasses.Slab.uniform
d_uniform_410 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_uniform_410 = erased
-- Once.CCC.Codegen.AllocExpandClasses.Alloc
d_Alloc_412 = ()
data T_Alloc_412 = C_alloc'45'slab_414 | C_alloc'45'pool_416
-- Once.CCC.Codegen.AllocExpandClasses.classes
d_classes_418 ::
  T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8
d_classes_418 v0 v1
  = case coe v0 of
      C_alloc'45'slab_414 -> coe d_slab_316 (coe v1)
      C_alloc'45'pool_416 -> coe d_pool_156 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.Choice.C
d_C_430 ::
  T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8
d_C_430 v0 v1 = coe d_classes_418 (coe v0) (coe v1)
-- Once.CCC.Codegen.AllocExpandClasses.Choice.asks
d_asks_434 ::
  T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  T_Alloc_412 -> T_Asks_336
d_asks_434 ~v0 v1 v2 = du_asks_434 v1 v2
du_asks_434 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  T_Alloc_412 -> T_Asks_336
du_asks_434 v0 v1
  = case coe v1 of
      C_alloc'45'slab_414 -> coe d_A_394 (coe v0)
      C_alloc'45'pool_416
        -> coe
             C_constructor_372 (coe du_small_170)
             (\ v2 -> coe du_in'45'range_174) (d_fits_178 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandClasses.Choice.small
d_small_436 ::
  T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_small_436 v0 v1
  = coe d_small_356 (coe du_asks_434 (coe v1) (coe v0))
-- Once.CCC.Codegen.AllocExpandClasses.Choice.in-range
d_in'45'range_440 ::
  T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_in'45'range_440 v0 v1
  = coe d_in'45'range_360 (coe du_asks_434 (coe v1) (coe v0))
-- Once.CCC.Codegen.AllocExpandClasses.Choice.fits
d_fits_444 ::
  T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_fits_444 v0 v1
  = coe d_fits_364 (coe du_asks_434 (coe v1) (coe v0))
-- Once.CCC.Codegen.AllocExpandClasses.Choice.uniform
d_uniform_450 ::
  T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3688] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_uniform_450 = erased
